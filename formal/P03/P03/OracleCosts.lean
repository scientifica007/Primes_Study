import P03.OracleModel

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

/-- Add one unit of depth without adding a query. -/
def liftStrategy : (k : Nat) → Strategy A B k → Strategy A B (k+1)
  | 0, s => Sum.inl s.down
  | k+1, s => match s with
    | Sum.inl z => Sum.inl z
    | Sum.inr (q, next) => Sum.inr (q, fun a => liftStrategy k (next a))

theorem run_liftStrategy (T : Table A) (k : Nat) (s : Strategy A B k) :
    run T (k+1) (liftStrategy k s) = run T k s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change _ = run T (k+1) s
    cases s with
    | inl z => rfl
    | inr p =>
      obtain ⟨q, next⟩ := p
      exact ih (next (T.mul q.1 q.2))

theorem adaptive_budget_mono (F : Table A → Prop) (target : Table A → B)
    {j k : Nat} (hle : j ≤ k) (hs : AdaptiveSolves F target j) :
    AdaptiveSolves F target k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  subst k
  induction d with
  | zero => exact hs
  | succ d ih =>
    obtain ⟨s, h⟩ := ih
    exact ⟨liftStrategy (j+d) s, fun T ht => (run_liftStrategy T (j+d) s).trans (h T ht)⟩

/-- A fixed ordered list of queries is a special deterministic tree. -/
def listStrategy : (qs : List (A × A)) → (List A → B) → Strategy A B qs.length
  | [], decode => ⟨decode []⟩
  | q :: qs, decode =>
      Sum.inr (q, fun a => listStrategy qs (fun replies => decode (a :: replies)))

theorem run_listStrategy (T : Table A) (qs : List (A × A)) (decode : List A → B) :
    run T qs.length (listStrategy qs decode) =
      decode (qs.map (fun q => T.mul q.1 q.2)) := by
  induction qs generalizing decode with
  | nil => rfl
  | cons q qs ih =>
    exact ih (fun replies => decode (T.mul q.1 q.2 :: replies))

theorem list_transcript_agree (T U : Table A) (qs : List (A × A))
    (he : qs.map (fun q => T.mul q.1 q.2) = qs.map (fun q => U.mul q.1 q.2))
    (q : A × A) (hq : q ∈ qs) : T.mul q.1 q.2 = U.mul q.1 q.2 := by
  induction qs with
  | nil => simp at hq
  | cons p ps ih =>
    have hh : T.mul p.1 p.2 = U.mul p.1 p.2 ∧
        ps.map (fun z => T.mul z.1 z.2) = ps.map (fun z => U.mul z.1 z.2) := by
      simpa only [List.map_cons, List.cons.injEq] using he
    rcases List.mem_cons.mp hq with h | h
    · subst q
      exact hh.1
    · exact ih hh.2 h

theorem nonadaptive_implies_adaptive (T0 : Table A) (F : Table A → Prop)
    (target : Table A → B) (k : Nat) (hs : NonadaptiveSolves F target k) :
    AdaptiveSolves F target k := by
  classical
  obtain ⟨Q, hQ, decode, hsolve⟩ := hs
  let qs := Q.toList
  let transcript : Table A → List A := fun T => qs.map (fun q => T.mul q.1 q.2)
  let output : List A → B := fun replies =>
    if h : ∃ U : Table A, F U ∧ transcript U = replies then target (Classical.choose h)
    else target T0
  have hl : qs.length ≤ k := by simpa [qs] using hQ
  apply adaptive_budget_mono F target hl
  refine ⟨listStrategy qs output, ?_⟩
  intro T ht
  rw [run_listStrategy]
  change output (transcript T) = target T
  have hex : ∃ U : Table A, F U ∧ transcript U = transcript T := ⟨T, ht, rfl⟩
  have hu := Classical.choose_spec hex
  have hagree : (fun q : ↥Q => (Classical.choose hex).mul q.val.1 q.val.2) =
      (fun q : ↥Q => T.mul q.val.1 q.val.2) := by
    funext q
    apply list_transcript_agree (Classical.choose hex) T qs hu.2 q.val
    simpa [qs] using q.property
  simp only [output, dif_pos hex]
  exact (hsolve _ hu.1).symm.trans ((congrArg decode hagree).trans (hsolve T ht))

theorem full_table_adaptive [Fintype A] (T0 : Table A) (F : Table A → Prop)
    (target : Table A → B) :
    AdaptiveSolves F target (Fintype.card A * Fintype.card A) :=
  nonadaptive_implies_adaptive T0 F target _ (full_table_nonadaptive T0 F target)

theorem adaptive_optimum_exists [Fintype A] (T0 : Table A) (F : Table A → Prop)
    (target : Table A → B) : ∃! k, IsOptimalBudget (AdaptiveSolves F target) k :=
  exists_unique_optimalBudget _ ⟨_, full_table_adaptive T0 F target⟩

/-- Postprocess only terminal answers; no new queries. -/
def mapStrategy (f : B → C) : (k : Nat) → Strategy A B k → Strategy A C k
  | 0, s => ⟨f s.down⟩
  | k+1, s => match s with
    | Sum.inl z => Sum.inl (f z)
    | Sum.inr (q, next) => Sum.inr (q, fun a => mapStrategy f k (next a))

theorem run_mapStrategy (f : B → C) (T : Table A) (k : Nat) (s : Strategy A B k) :
    run T k (mapStrategy f k s) = f (run T k s) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases s with
    | inl z => rfl
    | inr p =>
      obtain ⟨q, next⟩ := p
      exact ih (next (T.mul q.1 q.2))

theorem adaptive_decision_from_count [Fintype A] (F : Table A → Prop) (k : Nat)
    (hs : AdaptiveSolves F countE k) : AdaptiveSolves F emptyE k := by
  obtain ⟨s, h⟩ := hs
  refine ⟨mapStrategy (fun z : Nat => decide (z = 0)) k s, ?_⟩
  intro T ht
  rw [run_mapStrategy, h T ht, emptyE_eq_decide_count_zero]

theorem optimalBudget_le_of_imp {P Q : Nat → Prop} {p q : Nat}
    (hp : IsOptimalBudget P p) (hq : IsOptimalBudget Q q)
    (h : ∀ k, Q k → P k) : p ≤ q := by
  by_contra hn
  exact hp.2 q (Nat.lt_of_not_ge hn) (h q hq.1)

theorem adaptive_optimum_le_nonadaptive (T0 : Table A) (F : Table A → Prop)
    (target : Table A → B) {p q : Nat}
    (hp : IsOptimalBudget (AdaptiveSolves F target) p)
    (hq : IsOptimalBudget (NonadaptiveSolves F target) q) : p ≤ q :=
  optimalBudget_le_of_imp hp hq (nonadaptive_implies_adaptive T0 F target)

/-- Known means constant on the entire compatible fibre, including any
    entry inferable from side data by unrestricted computation. -/
def KnownOn (F : Table A → Prop) (q : A × A) : Prop :=
  ∀ T U, F T → F U → T.mul q.1 q.2 = U.mul q.1 q.2

theorem nonadaptive_remove_known (T0 : Table A) (F : Table A → Prop)
    (h0 : F T0) (target : Table A → B) (k : Nat)
    (hs : NonadaptiveSolves F target k) :
    ∃ Q : Finset (A × A), Q.card ≤ k ∧ (∀ q ∈ Q, ¬ KnownOn F q) ∧
      ∃ decode : (↥Q → A) → B,
        ∀ T, F T → decode (fun q => T.mul q.val.1 q.val.2) = target T := by
  classical
  obtain ⟨Q, hQ, decode, hsolve⟩ := hs
  let R := Q.filter (fun q => ¬ KnownOn F q)
  have hr : R ⊆ Q := Finset.filter_subset _ _
  refine ⟨R, (Finset.card_le_card hr).trans hQ, ?_, ?_⟩
  · intro q hq
    exact (Finset.mem_filter.mp hq).2
  · let extend : (↥R → A) → (↥Q → A) := fun replies q =>
      if h : q.val ∈ R then replies ⟨q.val, h⟩ else T0.mul q.val.1 q.val.2
    refine ⟨fun replies => decode (extend replies), ?_⟩
    intro T ht
    have he : extend (fun q => T.mul q.val.1 q.val.2) =
        (fun q : ↥Q => T.mul q.val.1 q.val.2) := by
      funext q
      by_cases hq : q.val ∈ R
      · simp [extend, hq]
      · have hk : KnownOn F q.val := by
          by_contra hn
          exact hq (Finset.mem_filter.mpr ⟨q.property, hn⟩)
        simp only [extend, dif_neg hq]
        exact hk T0 T h0 ht
    change decode (extend (fun q => T.mul q.val.1 q.val.2)) = target T
    rw [he, hsolve T ht]

/-- The exact table carrier is finite, because multiplication determines it. -/
theorem finite_tables [Fintype A] : Finite (Table A) :=
  Finite.of_injective (fun T : Table A => T.mul)
    (fun T U h => table_eq_of_mul_eq T U (fun a b => congrFun (congrFun h a) b))

inductive QueryMode
  | adaptive | nonadaptive

inductive SideModel
  | reduced | strong

def Solves (mode : QueryMode) (F : Table A → Prop) (target : Table A → B) :
    Nat → Prop :=
  match mode with
  | .adaptive => AdaptiveSolves F target
  | .nonadaptive => NonadaptiveSolves F target

def ModelFibre [Fintype A] (model : SideModel) (K : Set A) (r L : Nat)
    (T0 : Table A) : Table A → Prop :=
  match model with
  | .reduced => ReducedFibre K r L T0
  | .strong => StrongFibre K r L T0

theorem solves_full [Fintype A] (mode : QueryMode) (T0 : Table A)
    (F : Table A → Prop) (target : Table A → B) :
    Solves mode F target (Fintype.card A * Fintype.card A) := by
  cases mode with
  | adaptive => exact full_table_adaptive T0 F target
  | nonadaptive => exact full_table_nonadaptive T0 F target

theorem model_optimum_exists [Fintype A] (mode : QueryMode) (model : SideModel)
    (K : Set A) (r L : Nat) (T0 : Table A) (target : Table A → B) :
    ∃! k, IsOptimalBudget (Solves mode (ModelFibre model K r L T0) target) k :=
  exists_unique_optimalBudget _ ⟨_, solves_full mode T0 _ target⟩

/-- Costs of all consistent labelled fibres of order n.
    No reference table is given to an algorithm as an additional input:
    the existential strategy is selected separately for each known fibre. -/
def CostAtOrder (n L : Nat) (model : SideModel) (mode : QueryMode)
    (target : Table (Fin n) → B) (k : Nat) : Prop :=
  ∃ (T0 : Table (Fin n)) (K : Set (Fin n)) (r : Nat),
    ProperIdeal T0 K ∧ IsRank T0 r ∧
    IsOptimalBudget (Solves mode (ModelFibre model K r L T0) target) k

theorem costAtOrder_bound (n L : Nat) (model : SideModel) (mode : QueryMode)
    (target : Table (Fin n) → B) (k : Nat)
    (hk : CostAtOrder n L model mode target k) : k ≤ n*n := by
  obtain ⟨T0, K, r, _, _, ho⟩ := hk
  have hf : Solves mode (ModelFibre model K r L T0) target (n*n) := by
    simpa using solves_full mode T0 (ModelFibre model K r L T0) target
  by_contra hn
  exact ho.2 _ (Nat.lt_of_not_ge hn) hf

/-- Maximum of possible costs; zero by convention only when there are no
    consistent fibres, or when every consistent fibre has cost zero. -/
def IsWorstCost (P : Nat → Prop) (k : Nat) : Prop :=
  (∀ j, P j → j ≤ k) ∧ (k = 0 ∨ P k)

theorem exists_unique_worstCost (P : Nat → Prop) (N : Nat)
    (hN : ∀ j, P j → j ≤ N) : ∃! k, IsWorstCost P k := by
  classical
  let Bound : Nat → Prop := fun k => ∀ j, P j → j ≤ k
  have hex : ∃ k, Bound k := ⟨N, hN⟩
  let m := Nat.find hex
  have hm : Bound m := Nat.find_spec hex
  have hmax : m = 0 ∨ P m := by
    by_cases hz : m = 0
    · exact Or.inl hz
    · right
      by_contra hn
      have hb : Bound (m-1) := by
        intro j hj
        have hle := hm j hj
        have hne : j ≠ m := fun he => hn (he ▸ hj)
        omega
      have hlt : m-1 < Nat.find hex := by
        change m-1 < m
        omega
      exact Nat.find_min hex hlt hb
  refine ⟨m, ⟨hm, hmax⟩, ?_⟩
  intro k hk
  apply Nat.le_antisymm
  · rcases hk.2 with hz | hp
    · omega
    · exact hm k hp
  · rcases hmax with hz | hp
    · omega
    · exact hk.1 m hp

theorem worstCost_exists (n L : Nat) (model : SideModel) (mode : QueryMode)
    (target : Table (Fin n) → B) :
    ∃! k, IsWorstCost (CostAtOrder n L model mode target) k :=
  exists_unique_worstCost _ (n*n) (fun k hk => costAtOrder_bound n L model mode target k hk)

end P03
