import P03.OracleCosts

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u v
variable {A : Type u} {B : Type v}

/-- Update the compatible fibre with one received reply. -/
def ReplyFibre (F : Table A → Prop) (q : A × A) (a : A) : Table A → Prop :=
  fun T => F T ∧ T.mul q.1 q.2 = a

/-- Every charged query must distinguish two still-compatible tables.
    Inconsistent branches may terminate without issuing a query. -/
def Informative : (k : Nat) → (Table A → Prop) → Strategy A B k → Prop
  | 0, _, _ => True
  | k+1, F, s => match s with
    | Sum.inl _ => True
    | Sum.inr (q, next) =>
      ¬ KnownOn F q ∧ ∀ a, Informative k (ReplyFibre F q a) (next a)

theorem liftStrategy_informative (k : Nat) (F : Table A → Prop) (s : Strategy A B k)
    (hs : Informative k F s) : Informative (k+1) F (liftStrategy k s) := by
  induction k generalizing F with
  | zero => trivial
  | succ k ih =>
    cases s with
    | inl z => trivial
    | inr p =>
      obtain ⟨q, next⟩ := p
      change ¬ KnownOn F q ∧ (∀ a, Informative k (ReplyFibre F q a) (next a)) at hs
      change ¬ KnownOn F q ∧
        (∀ a, Informative (k+1) (ReplyFibre F q a) (liftStrategy k (next a)))
      exact ⟨hs.1, fun a => ih _ _ (hs.2 a)⟩

/-- Remove all queries determined by the currently compatible fibre,
    preserving outputs on that fibre and not increasing depth. -/
theorem normalize_strategy (fallback : B) (k : Nat) (F : Table A → Prop)
    (s : Strategy A B k) :
    ∃ t : Strategy A B k, Informative k F t ∧
      ∀ T, F T → run T k t = run T k s := by
  classical
  induction k generalizing F with
  | zero => exact ⟨s, trivial, fun _ _ => rfl⟩
  | succ k ih =>
    cases s with
    | inl z => exact ⟨Sum.inl z, trivial, fun _ _ => rfl⟩
    | inr p =>
      obtain ⟨q, next⟩ := p
      by_cases hk : KnownOn F q
      · by_cases hex : ∃ T, F T
        · obtain ⟨U, hu⟩ := hex
          obtain ⟨t, ht, he⟩ := ih F (next (U.mul q.1 q.2))
          refine ⟨liftStrategy k t, liftStrategy_informative k F t ht, ?_⟩
          intro T hT
          have hq := hk T U hT hu
          change run T (k+1) (liftStrategy k t) = run T k (next (T.mul q.1 q.2))
          rw [run_liftStrategy, he T hT, hq]
        · exact ⟨Sum.inl fallback, trivial, fun T hT => False.elim (hex ⟨T,hT⟩)⟩
      · have hsub : ∀ a, ∃ t : Strategy A B k, Informative k (ReplyFibre F q a) t ∧
            ∀ T, ReplyFibre F q a T → run T k t = run T k (next a) :=
          fun a => ih (ReplyFibre F q a) (next a)
        let child : A → Strategy A B k := fun a => Classical.choose (hsub a)
        refine ⟨Sum.inr (q, child), ?_, ?_⟩
        · exact ⟨hk, fun a => (Classical.choose_spec (hsub a)).1⟩
        · intro T ht
          exact (Classical.choose_spec (hsub (T.mul q.1 q.2))).2 T ⟨ht, rfl⟩

theorem adaptive_normalized_iff (fallback : B) (F : Table A → Prop)
    (target : Table A → B) (k : Nat) :
    AdaptiveSolves F target k ↔
      ∃ s : Strategy A B k, Informative k F s ∧ ∀ T, F T → run T k s = target T := by
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨t, ht, he⟩ := normalize_strategy fallback k F s
    exact ⟨t, ht, fun T hT => (he T hT).trans (hs T hT)⟩
  · rintro ⟨s, _, hs⟩
    exact ⟨s, hs⟩

theorem reply_known (F : Table A → Prop) (q : A × A) (a : A) :
    KnownOn (ReplyFibre F q a) q := by
  intro T U ht hu
  exact ht.2.trans hu.2.symm

theorem known_restrict (F G : Table A → Prop) (q : A × A)
    (h : ∀ T, G T → F T) (hk : KnownOn F q) : KnownOn G q :=
  fun T U ht hu => hk T U (h T ht) (h U hu)

theorem list_map_eq_of_agree (T U : Table A) (qs : List (A × A))
    (h : ∀ q ∈ qs, T.mul q.1 q.2 = U.mul q.1 q.2) :
    qs.map (fun q => T.mul q.1 q.2) = qs.map (fun q => U.mul q.1 q.2) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [List.map_cons, List.map_cons, h q (by simp)]
    exact congrArg (List.cons (U.mul q.1 q.2)) (ih (fun p hp => h p (by simp [hp])))

def ListSolves (F : Table A → Prop) (target : Table A → B) (k : Nat) : Prop :=
  ∃ qs : List (A × A), qs.length ≤ k ∧ ∃ decode : List A → B,
    ∀ T, F T → decode (qs.map (fun q => T.mul q.1 q.2)) = target T

/-- Duplicate queries in a fixed list supply no extra information. -/
theorem listSolves_to_nonadaptive (fallback : B) (F : Table A → Prop)
    (target : Table A → B) (k : Nat) (hs : ListSolves F target k) :
    NonadaptiveSolves F target k := by
  classical
  obtain ⟨qs, hq, decode, hd⟩ := hs
  let Q := qs.toFinset
  let transcript : Table A → (↥Q → A) := fun T q => T.mul q.val.1 q.val.2
  let out : (↥Q → A) → B := fun replies =>
    if h : ∃ U : Table A, F U ∧ transcript U = replies then target (Classical.choose h)
    else fallback
  refine ⟨Q, (List.toFinset_card_le qs).trans hq, out, ?_⟩
  intro T ht
  change out (transcript T) = target T
  have hex : ∃ U : Table A, F U ∧ transcript U = transcript T := ⟨T, ht, rfl⟩
  have hu := Classical.choose_spec hex
  have he : qs.map (fun q => (Classical.choose hex).mul q.1 q.2) =
      qs.map (fun q => T.mul q.1 q.2) := by
    apply list_map_eq_of_agree
    intro q hq'
    exact congrFun hu.2 ⟨q, by simp [Q, hq']⟩
  simp only [out, dif_pos hex]
  exact (hd _ hu.1).symm.trans ((congrArg decode he).trans (hd T ht))

theorem nonadaptive_to_listSolves (fallback : B) (F : Table A → Prop)
    (target : Table A → B) (k : Nat) (hs : NonadaptiveSolves F target k) :
    ListSolves F target k := by
  classical
  obtain ⟨Q, hQ, decode, hd⟩ := hs
  let qs := Q.toList
  let transcript : Table A → List A := fun T => qs.map (fun q => T.mul q.1 q.2)
  let out : List A → B := fun replies =>
    if h : ∃ U : Table A, F U ∧ transcript U = replies then target (Classical.choose h)
    else fallback
  refine ⟨qs, by simpa [qs] using hQ, out, ?_⟩
  intro T ht
  change out (transcript T) = target T
  have hex : ∃ U : Table A, F U ∧ transcript U = transcript T := ⟨T, ht, rfl⟩
  have hu := Classical.choose_spec hex
  have he : (fun q : ↥Q => (Classical.choose hex).mul q.val.1 q.val.2) =
      (fun q : ↥Q => T.mul q.val.1 q.val.2) := by
    funext q
    apply list_transcript_agree (Classical.choose hex) T qs hu.2 q.val
    simp [qs]
  simp only [out, dif_pos hex]
  exact (hd _ hu.1).symm.trans ((congrArg decode he).trans (hd T ht))

theorem listSolves_iff_nonadaptive (fallback : B) (F : Table A → Prop)
    (target : Table A → B) (k : Nat) :
    ListSolves F target k ↔ NonadaptiveSolves F target k :=
  ⟨listSolves_to_nonadaptive fallback F target k,
    nonadaptive_to_listSolves fallback F target k⟩

end P03
