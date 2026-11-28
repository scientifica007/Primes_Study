import P03.Foundations

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u v
variable {A : Type u} {B : Type v}

/-- A designated nonempty proper two-sided ideal. -/
def ProperIdeal (T : Table A) (K : Set A) : Prop :=
  (∃ x, x ∈ K) ∧ (∃ x, x ∉ K) ∧
  (∀ a k, k ∈ K → T.mul a k ∈ K ∧ T.mul k a ∈ K)

noncomputable def mask (K : Set A) (x : A) : Option A := by
  classical
  exact if x ∈ K then none else some x

def leftIdeal (T : Table A) (x : A) : Set A := {y | ∃ a, T.mul a x = y}
def rightIdeal (T : Table A) (x : A) : Set A := {y | ∃ a, T.mul x a = y}
def twoSidedIdeal (T : Table A) (x : A) : Set A :=
  {y | ∃ a b, T.mul (T.mul a x) b = y}

def UnitLabel (T : Table A) (x : A) : Prop :=
  ∃ y, T.mul x y = T.one ∧ T.mul y x = T.one

def Regular (T : Table A) (x : A) : Prop :=
  ∃ y, T.mul (T.mul x y) x = x

def Idempotent (T : Table A) (x : A) : Prop := T.mul x x = x

noncomputable def generatorSetsOfSize [Fintype A] (T : Table A) (j : Nat) :
    Finset (Finset A) := by
  classical
  exact (Finset.univ.powersetCard j).filter (fun S => Generates T (↑S : Set A))

noncomputable def g [Fintype A] (T : Table A) (j : Nat) : Nat :=
  (generatorSetsOfSize T j).card

/-- Rank as a predicate, avoiding an arbitrary default on impossible inputs. -/
def IsRank [Fintype A] (T : Table A) (r : Nat) : Prop :=
  0 < g T r ∧ ∀ j < r, g T j = 0

def InclusionMinimal (T : Table A) (S : Finset A) : Prop :=
  Generates T (↑S : Set A) ∧
  ∀ R : Finset A, R ⊂ S → ¬ Generates T (↑R : Set A)

noncomputable def h [Fintype A] (T : Table A) (j : Nat) : Nat := by
  classical
  exact ((Finset.univ.powersetCard j).filter (InclusionMinimal T)).card

/-- Draft fibre presentation: equality of the labelled masked product table,
    supplied ideal-factor products, one-sided principal ideals and statistics.
    Equivalence to every detail of the manuscript metadata remains to be proved. -/
def SameReduced [Fintype A] (K : Set A) (r L : Nat) (T U : Table A) : Prop :=
  ProperIdeal T K ∧ ProperIdeal U K ∧
  (∀ a b, mask K (T.mul a b) = mask K (U.mul a b)) ∧
  (∀ a b, a ∈ K ∨ b ∈ K → T.mul a b = U.mul a b) ∧
  (∀ x, leftIdeal T x = leftIdeal U x ∧ rightIdeal T x = rightIdeal U x) ∧
  IsRank T r ∧ IsRank U r ∧
  (∀ j ≤ L, g T (r+j) = g U (r+j))

def SameStrong [Fintype A] (K : Set A) (r L : Nat) (T U : Table A) : Prop :=
  SameReduced K r L T U ∧
  (∀ j, h T j = h U j) ∧
  (∀ x, twoSidedIdeal T x = twoSidedIdeal U x) ∧
  (∀ x, UnitLabel T x ↔ UnitLabel U x) ∧
  (∀ a b, UnitLabel T a ∨ UnitLabel T b → T.mul a b = U.mul a b) ∧
  (∀ x, Regular T x ↔ Regular U x) ∧
  (∀ x, Idempotent T x ↔ Idempotent U x) ∧
  (∀ x, twoSidedIdeal T x ≠ Set.univ →
    ∀ a b, a ∈ twoSidedIdeal T x → b ∈ twoSidedIdeal T x →
      T.mul a b = U.mul a b)

noncomputable def countE [Fintype A] (T : Table A) : Nat := by
  classical
  exact (Finset.univ.filter (Indispensable T)).card

/-- True means the indispensable set is empty. -/
noncomputable def emptyE (T : Table A) : Bool := by
  classical
  exact decide (∀ x, ¬ Indispensable T x)

/-- Bounded-depth deterministic decision trees. Early stopping is permitted. -/
def Strategy (A : Type u) (B : Type v) : Nat → Type (max u v)
  | 0 => ULift.{u} B
  | k+1 => Sum B ((A × A) × (A → Strategy A B k))

def run (T : Table A) : (k : Nat) → Strategy A B k → B
  | 0, b => b.down
  | k+1, s =>
      match s with
      | Sum.inl b => b
      | Sum.inr (q, next) => run T k (next (T.mul q.1 q.2))

def AdaptiveSolves (F : Table A → Prop) (target : Table A → B)
    (k : Nat) : Prop :=
  ∃ s : Strategy A B k, ∀ T, F T → run T k s = target T

def NonadaptiveSolves (F : Table A → Prop) (target : Table A → B)
    (k : Nat) : Prop :=
  ∃ Q : Finset (A × A), Q.card ≤ k ∧
    ∃ decode : (↥Q → A) → B,
      ∀ T, F T → decode (fun q => T.mul q.val.1 q.val.2) = target T

theorem strong_implies_reduced [Fintype A] {K : Set A} {r L : Nat}
    {T U : Table A} (hs : SameStrong K r L T U) :
    SameReduced K r L T U := hs.1

theorem adaptive_zero_indistinguishable (F : Table A → Prop) (target : Table A → B)
    (hsolve : AdaptiveSolves F target 0) {T U : Table A} (ht : F T) (hu : F U) :
    target T = target U := by
  obtain ⟨s, hs⟩ := hsolve
  exact (hs T ht).symm.trans (hs U hu)

theorem nonadaptive_transcript_indistinguishable
    (Q : Finset (A × A)) (decode : (↥Q → A) → B)
    (T U : Table A)
    (hagree : ∀ q : ↥Q, T.mul q.val.1 q.val.2 = U.mul q.val.1 q.val.2) :
    decode (fun q => T.mul q.val.1 q.val.2) =
      decode (fun q => U.mul q.val.1 q.val.2) := by
  apply congrArg decode
  funext q
  exact hagree q


/-- The full labelled carrier is a positive generating set. -/
theorem generates_univ (T : Table A) : Generates T (Set.univ : Set A) := by
  intro x
  exact Generated.seed x (Set.mem_univ x)

theorem g_card_pos [Fintype A] (T : Table A) : 0 < g T (Fintype.card A) := by
  classical
  unfold g
  apply Finset.card_pos.mpr
  refine ⟨Finset.univ, ?_⟩
  simp only [generatorSetsOfSize, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨⟨by simp, by simp⟩, by simpa using generates_univ T⟩

theorem exists_rank [Fintype A] (T : Table A) : ∃ r, IsRank T r := by
  classical
  have hex : ∃ j, 0 < g T j := ⟨Fintype.card A, g_card_pos T⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  intro j hj
  have hn : ¬ 0 < g T j := Nat.find_min hex hj
  omega

theorem rank_unique [Fintype A] (T : Table A) {r s : Nat}
    (hr : IsRank T r) (hs : IsRank T s) : r = s := by
  rcases lt_trichotomy r s with h | h | h
  · have hzero := hs.2 r h
    have hpos := hr.1
    omega
  · exact h
  · have hzero := hr.2 s h
    have hpos := hs.1
    omega

theorem exists_unique_rank [Fintype A] (T : Table A) : ∃! r, IsRank T r := by
  obtain ⟨r, hr⟩ := exists_rank T
  exact ⟨r, hr, fun s hs => rank_unique T hs hr⟩

/-- Multiplication determines the identity, hence the complete Table. -/
theorem table_eq_of_mul_eq (T U : Table A)
    (h : ∀ a b, T.mul a b = U.mul a b) : T = U := by
  cases T with
  | mk m e ha hl hr =>
    cases U with
    | mk m' e' ha' hl' hr' =>
      have hm : m = m' := funext (fun a => funext (fun b => h a b))
      subst m'
      have he : e = e' := (hr' e).symm.trans (hl e')
      subst e'
      rfl

/-- Any target on tables can be computed from a complete ordered-pair transcript.
    The reference table provides a total decoder even on impossible transcripts. -/
theorem full_table_nonadaptive [Fintype A] (T0 : Table A)
    (F : Table A → Prop) (target : Table A → B) :
    NonadaptiveSolves F target (Fintype.card A * Fintype.card A) := by
  classical
  let Q : Finset (A × A) := Finset.univ
  let transcript : Table A → (↥Q → A) := fun T q => T.mul q.val.1 q.val.2
  let decode : (↥Q → A) → B := fun t =>
    if h : ∃ U : Table A, transcript U = t then target (Classical.choose h)
    else target T0
  refine ⟨Q, ?_, decode, ?_⟩
  · simp [Q, Fintype.card_prod]
  · intro T _
    change decode (transcript T) = target T
    have hex : ∃ U : Table A, transcript U = transcript T := ⟨T, rfl⟩
    have he := Classical.choose_spec hex
    have htab : Classical.choose hex = T := by
      apply table_eq_of_mul_eq
      intro a b
      exact congrFun he ⟨(a,b), by simp [Q]⟩
    simp only [decode, dif_pos hex, htab]

/-- Least feasible natural-number budget; applies to either strategy model
    once feasibility has been established. -/
def IsOptimalBudget (P : Nat → Prop) (k : Nat) : Prop :=
  P k ∧ ∀ j < k, ¬ P j

theorem exists_unique_optimalBudget (P : Nat → Prop) (hex : ∃ k, P k) :
    ∃! k, IsOptimalBudget P k := by
  classical
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun j hj => Nat.find_min hex hj⟩, ?_⟩
  intro k hk
  rcases lt_trichotomy k (Nat.find hex) with h | h | h
  · exact False.elim (Nat.find_min hex h hk.1)
  · exact h
  · exact False.elim (hk.2 _ h (Nat.find_spec hex))

theorem nonadaptive_optimum_exists [Fintype A] (T0 : Table A)
    (F : Table A → Prop) (target : Table A → B) :
    ∃! k, IsOptimalBudget (NonadaptiveSolves F target) k :=
  exists_unique_optimalBudget _ ⟨_, full_table_nonadaptive T0 F target⟩

def ReducedFibre [Fintype A] (K : Set A) (r L : Nat) (T0 : Table A) :
    Table A → Prop := SameReduced K r L T0

def StrongFibre [Fintype A] (K : Set A) (r L : Nat) (T0 : Table A) :
    Table A → Prop := SameStrong K r L T0

theorem reduced_fibre_nonempty [Fintype A] (K : Set A) (r L : Nat)
    (T0 : Table A) (hi : ProperIdeal T0 K) (hr : IsRank T0 r) :
    ∃ T, ReducedFibre K r L T0 T := by
  exact ⟨T0, hi, hi, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ => ⟨rfl, rfl⟩, hr, hr, fun _ _ => rfl⟩

theorem strong_fibre_nonempty [Fintype A] (K : Set A) (r L : Nat)
    (T0 : Table A) (hi : ProperIdeal T0 K) (hr : IsRank T0 r) :
    ∃ T, StrongFibre K r L T0 T := by
  have hred : SameReduced K r L T0 T0 :=
    ⟨hi, hi, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ => ⟨rfl, rfl⟩, hr, hr, fun _ _ => rfl⟩
  exact ⟨T0, hred, fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl,
    fun _ _ _ => rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ _ _ _ _ _ => rfl⟩

theorem adaptive_restrict (F G : Table A → Prop) (target : Table A → B)
    (k : Nat) (hFG : ∀ T, G T → F T) (hs : AdaptiveSolves F target k) :
    AdaptiveSolves G target k := by
  obtain ⟨s, h⟩ := hs
  exact ⟨s, fun T ht => h T (hFG T ht)⟩

theorem nonadaptive_restrict (F G : Table A → Prop) (target : Table A → B)
    (k : Nat) (hFG : ∀ T, G T → F T) (hs : NonadaptiveSolves F target k) :
    NonadaptiveSolves G target k := by
  obtain ⟨Q, hQ, decode, h⟩ := hs
  exact ⟨Q, hQ, decode, fun T ht => h T (hFG T ht)⟩

theorem emptyE_eq_decide_count_zero [Fintype A] (T : Table A) :
    emptyE T = decide (countE T = 0) := by
  classical
  have he : (∀ x, ¬ Indispensable T x) ↔ countE T = 0 := by
    unfold countE
    constructor
    · intro hn
      apply Finset.card_eq_zero.mpr
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.not_mem_empty, iff_false]
      exact hn x
    · intro hc x hx
      have hz := Finset.card_eq_zero.mp hc
      have hm : x ∈ Finset.univ.filter (Indispensable T) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      rw [hz] at hm
      exact Finset.not_mem_empty x hm
  unfold emptyE
  simp only [he]

theorem nonadaptive_decision_from_count [Fintype A] (F : Table A → Prop)
    (k : Nat) (hs : NonadaptiveSolves F countE k) :
    NonadaptiveSolves F emptyE k := by
  obtain ⟨Q, hQ, decode, h⟩ := hs
  refine ⟨Q, hQ, fun t => decide (decode t = 0), ?_⟩
  intro T ht
  change decide (decode (fun q => T.mul q.val.1 q.val.2) = 0) = emptyE T
  rw [h T ht, emptyE_eq_decide_count_zero]

/-- Quotient multiplication on the image of mask; the unused some-labels
    inside K are harmless auxiliary inputs, never quotient elements. -/
noncomputable def quotientMul (T : Table A) (K : Set A) : Option A → Option A → Option A
  | some a, some b => mask K (T.mul a b)
  | _, _ => none

theorem quotient_mul_mask (T : Table A) (K : Set A)
    (hi : ProperIdeal T K) (a b : A) :
    quotientMul T K (mask K a) (mask K b) = mask K (T.mul a b) := by
  classical
  by_cases ha : a ∈ K
  · have hab := (hi.2.2 b a ha).2
    simp [mask, ha, hab, quotientMul]
  · by_cases hb : b ∈ K
    · have hab := (hi.2.2 a b hb).1
      simp [mask, ha, hb, hab, quotientMul]
    · simp [mask, ha, hb, quotientMul]

theorem masked_mul_iff_quotient_mul (T U : Table A) (K : Set A) :
    (∀ a b, mask K (T.mul a b) = mask K (U.mul a b)) ↔
    (∀ x y, quotientMul T K x y = quotientMul U K x y) := by
  constructor
  · intro h x y
    cases x <;> cases y <;> simp [quotientMul, h]
  · intro h a b
    exact h (some a) (some b)

theorem one_not_mem_ideal (T : Table A) (K : Set A) (hi : ProperIdeal T K) :
    T.one ∉ K := by
  intro h
  obtain ⟨x, hx⟩ := hi.2.1
  exact hx (by simpa [T.mul_one] using (hi.2.2 x T.one h).1)

theorem masked_mul_determines_one (T U : Table A) (K : Set A)
    (ht : ProperIdeal T K) (hu : ProperIdeal U K)
    (h : ∀ a b, mask K (T.mul a b) = mask K (U.mul a b)) :
    T.one = U.one := by
  classical
  have he := h T.one U.one
  have hT := one_not_mem_ideal T K ht
  have hU := one_not_mem_ideal U K hu
  simp [T.one_mul, U.mul_one, mask, hT, hU] at he
  exact he.symm


end P03
