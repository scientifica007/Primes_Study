import Mathlib

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u

/-- Explicit operations on a fixed labelled carrier, allowing several tables
    on that same carrier without competing typeclass instances. -/
structure Table (A : Type u) where
  mul : A → A → A
  one : A
  assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a

variable {A : Type u}

/-- Positive generation: no rule supplies the identity for free. -/
inductive Generated (T : Table A) (S : Set A) : A → Prop
  | seed (x : A) : x ∈ S → Generated T S x
  | step (x y : A) : Generated T S x → Generated T S y →
      Generated T S (T.mul x y)

def Generates (T : Table A) (S : Set A) : Prop :=
  ∀ x, Generated T S x

def Indispensable (T : Table A) (t : A) : Prop :=
  ∀ S : Set A, Generates T S → t ∈ S

def NoWitness (T : Table A) (t : A) : Prop :=
  ∀ a b : A, a ≠ t → b ≠ t → T.mul a b ≠ t

theorem generated_mono (T : Table A) {S R : Set A} (hSR : S ⊆ R)
    {x : A} (hx : Generated T S x) : Generated T R x := by
  induction hx with
  | seed a ha => exact Generated.seed a (hSR ha)
  | step a b _ _ iha ihb => exact Generated.step a b iha ihb

theorem generated_avoids (T : Table A) (t : A) (S : Set A)
    (h : NoWitness T t) (hs : ∀ a ∈ S, a ≠ t)
    {x : A} (hx : Generated T S x) : x ≠ t := by
  induction hx with
  | seed a ha => exact hs a ha
  | step a b _ _ iha ihb => exact h a b iha ihb

/-- Manuscript Lemma 2, positive-derivation version. -/
theorem indispensable_iff_noWitness (T : Table A) (t : A) :
    Indispensable T t ↔ NoWitness T t := by
  classical
  constructor
  · intro h a b ha hb hab
    let S : Set A := {x | x ≠ t}
    have ht : Generated T S t := by
      rw [← hab]
      exact Generated.step a b (Generated.seed a ha) (Generated.seed b hb)
    have hgen : Generates T S := by
      intro x
      by_cases hx : x = t
      · subst x
        exact ht
      · exact Generated.seed x hx
    exact (h S hgen) rfl
  · intro h S hgen
    by_contra hn
    have hs : ∀ a ∈ S, a ≠ t := by
      intro a ha he
      exact hn (he ▸ ha)
    exact (generated_avoids T t S h hs (hgen t)) rfl

theorem dispensable_iff_witness (T : Table A) (t : A) :
    ¬ Indispensable T t ↔ ∃ a b : A, a ≠ t ∧ b ≠ t ∧ T.mul a b = t := by
  classical
  rw [indispensable_iff_noWitness]
  unfold NoWitness
  push_neg
  rfl

/-- Evaluate a list; the empty list is allowed here only as an auxiliary value. -/
def wordValue (T : Table A) : List A → A
  | [] => T.one
  | a :: l => T.mul a (wordValue T l)

theorem wordValue_append (T : Table A) (l r : List A) :
    wordValue T (l ++ r) = T.mul (wordValue T l) (wordValue T r) := by
  induction l with
  | nil => simp [wordValue, T.one_mul]
  | cons a l ih => simp [wordValue, ih, T.assoc]

def PositiveWord (T : Table A) (S : Set A) (x : A) : Prop :=
  ∃ l : List A, l ≠ [] ∧ (∀ a ∈ l, a ∈ S) ∧ wordValue T l = x

/-- Explicit bridge to the positive-word convention in the manuscript. -/
theorem generated_iff_positiveWord (T : Table A) (S : Set A) (x : A) :
    Generated T S x ↔ PositiveWord T S x := by
  constructor
  · intro h
    induction h with
    | seed a ha =>
        exact ⟨[a], by simp, by simpa, by simp [wordValue, T.mul_one]⟩
    | step a b _ _ iha ihb =>
        obtain ⟨l, hl, hS, he⟩ := iha
        obtain ⟨r, hr, hR, hf⟩ := ihb
        refine ⟨l ++ r, by simp [hl], ?_, ?_⟩
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hS y hy
          · exact hR y hy
        · rw [wordValue_append, he, hf]
  · rintro ⟨l, hl, hS, he⟩
    have aux : ∀ k : List A, k ≠ [] → (∀ a ∈ k, a ∈ S) →
        Generated T S (wordValue T k) := by
      intro k
      induction k with
      | nil => simp
      | cons a r ih =>
          intro _ h
          have ha : a ∈ S := h a (by simp)
          by_cases hr : r = []
          · subst r
            simpa [wordValue, T.mul_one] using (Generated.seed (T := T) a ha)
          · exact Generated.step a (wordValue T r) (Generated.seed a ha)
              (ih hr (fun y hy => h y (by simp [hy])))
    rw [← he]
    exact aux l hl hS

end P03
