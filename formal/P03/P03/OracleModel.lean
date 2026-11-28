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
  | 0 => B
  | k+1 => Sum B ((A × A) × (A → Strategy A B k))

def run (T : Table A) : (k : Nat) → Strategy A B k → B
  | 0, b => b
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

end P03
