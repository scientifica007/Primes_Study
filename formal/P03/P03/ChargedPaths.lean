import P03.OracleNormalization

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u v
variable {A : Type u} {B : Type v}

/-- Charge only queries whose answers are not determined by the current fibre.
    The depth parameter bounds raw steps, not the charged steps. -/
noncomputable def chargedCost (T : Table A) : (d : Nat) →
    (Table A → Prop) → Strategy A B d → Nat
  | 0, _, _ => 0
  | d+1, F, s => match s with
    | Sum.inl _ => 0
    | Sum.inr (q, next) => by
      classical
      exact (if KnownOn F q then 0 else 1) +
        chargedCost T d (ReplyFibre F q (T.mul q.1 q.2)) (next (T.mul q.1 q.2))

theorem chargedCost_le_depth (T : Table A) (d : Nat) (F : Table A → Prop)
    (s : Strategy A B d) : chargedCost T d F s ≤ d := by
  classical
  induction d generalizing F with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    cases s with
    | inl z => exact Nat.zero_le _
    | inr p =>
      obtain ⟨q, next⟩ := p
      have hb := ih (ReplyFibre F q (T.mul q.1 q.2)) (next (T.mul q.1 q.2))
      change (if KnownOn F q then 0 else 1) +
        chargedCost T d (ReplyFibre F q (T.mul q.1 q.2)) (next (T.mul q.1 q.2)) ≤ d+1
      split <;> omega

/-- Terminal answer at any permitted depth. -/
def stopStrategy (z : B) : (k : Nat) → Strategy A B k
  | 0 => ⟨z⟩
  | _+1 => Sum.inl z

theorem run_stopStrategy (T : Table A) (z : B) (k : Nat) :
    run T k (stopStrategy z k) = z := by
  cases k <;> rfl

/-- A bound on charges on feasible histories is enough for a tree
    of that depth. Impossible histories can stop with any answer. -/
theorem compress_charged (fallback : B) (d : Nat) (F : Table A → Prop)
    (s : Strategy A B d) (k : Nat)
    (hb : ∀ T, F T → chargedCost T d F s ≤ k) :
    ∃ t : Strategy A B k, ∀ T, F T → run T k t = run T d s := by
  classical
  induction d generalizing F k with
  | zero =>
    exact ⟨stopStrategy s.down k, fun T _ => run_stopStrategy T s.down k⟩
  | succ d ih =>
    cases s with
    | inl z => exact ⟨stopStrategy z k, fun T _ => run_stopStrategy T z k⟩
    | inr p =>
      obtain ⟨q, next⟩ := p
      by_cases hex : ∃ T, F T
      · obtain ⟨U, hu⟩ := hex
        by_cases hk : KnownOn F q
        · let a := U.mul q.1 q.2
          let G := ReplyFibre F q a
          have hG : ∀ T, F T → G T := fun T ht => ⟨ht, hk T U ht hu⟩
          have hc : ∀ T, G T → chargedCost T d G (next a) ≤ k := by
            intro T ht
            have hbt := hb T ht.1
            change (if KnownOn F q then 0 else 1) +
              chargedCost T d (ReplyFibre F q (T.mul q.1 q.2))
                (next (T.mul q.1 q.2)) ≤ k at hbt
            rw [if_pos hk, zero_add, ht.2] at hbt
            exact hbt
          obtain ⟨t, ht⟩ := ih G (next a) k hc
          refine ⟨t, ?_⟩
          intro T hT
          change run T k t = run T d (next (T.mul q.1 q.2))
          rw [(hG T hT).2]
          exact ht T (hG T hT)
        · have hpos : 0 < k := by
            have hbu := hb U hu
            change (if KnownOn F q then 0 else 1) +
              chargedCost U d (ReplyFibre F q (U.mul q.1 q.2))
                (next (U.mul q.1 q.2)) ≤ k at hbu
            rw [if_neg hk] at hbu
            omega
          cases k with
          | zero => omega
          | succ k =>
            have hc : ∀ a : A, ∀ T, ReplyFibre F q a T →
                chargedCost T d (ReplyFibre F q a) (next a) ≤ k := by
              intro a T ht
              have hbt := hb T ht.1
              change (if KnownOn F q then 0 else 1) +
                chargedCost T d (ReplyFibre F q (T.mul q.1 q.2))
                  (next (T.mul q.1 q.2)) ≤ k+1 at hbt
              rw [if_neg hk, ht.2] at hbt
              omega
            have hsub : ∀ a, ∃ t : Strategy A B k,
                ∀ T, ReplyFibre F q a T → run T k t = run T d (next a) :=
              fun a => ih (ReplyFibre F q a) (next a) k (hc a)
            let child : A → Strategy A B k := fun a => Classical.choose (hsub a)
            refine ⟨Sum.inr (q, child), ?_⟩
            intro T ht
            exact Classical.choose_spec (hsub (T.mul q.1 q.2)) T ⟨ht, rfl⟩
      · exact ⟨stopStrategy fallback k, fun T ht => False.elim (hex ⟨T, ht⟩)⟩

def ChargedSolves (F : Table A → Prop) (target : Table A → B) (k : Nat) : Prop :=
  ∃ (d : Nat) (s : Strategy A B d),
    ∀ T, F T → run T d s = target T ∧ chargedCost T d F s ≤ k

theorem chargedSolves_iff_adaptive (fallback : B) (F : Table A → Prop)
    (target : Table A → B) (k : Nat) :
    ChargedSolves F target k ↔ AdaptiveSolves F target k := by
  constructor
  · rintro ⟨d, s, hs⟩
    obtain ⟨t, ht⟩ := compress_charged fallback d F s k (fun T hT => (hs T hT).2)
    exact ⟨t, fun T hT => (ht T hT).trans (hs T hT).1⟩
  · rintro ⟨s, hs⟩
    exact ⟨k, s, fun T ht => ⟨hs T ht, chargedCost_le_depth T k F s⟩⟩

end P03
