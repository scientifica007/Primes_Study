import P03.OracleModel

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u
variable {A : Type u}

/-- The actual labelled quotient carrier, without unused interior some-labels. -/
def ReesCarrier (K : Set A) := ↥(Set.range (mask K))

noncomputable def reesMap (K : Set A) (a : A) : ReesCarrier K :=
  ⟨mask K a, ⟨a, rfl⟩⟩

theorem reesMap_surjective (K : Set A) : Function.Surjective (reesMap K) := by
  rintro ⟨x, a, rfl⟩
  exact ⟨a, rfl⟩

theorem mask_eq_iff (K : Set A) (a b : A) :
    mask K a = mask K b ↔ a = b ∨ (a ∈ K ∧ b ∈ K) := by
  classical
  by_cases ha : a ∈ K <;> by_cases hb : b ∈ K
  · simp [mask, ha, hb]
  · have hn : a ≠ b := fun he => hb (he ▸ ha)
    simp [mask, ha, hb, hn]
  · have hn : a ≠ b := fun he => ha (he.symm ▸ hb)
    simp [mask, ha, hb, hn]
  · simp [mask, ha, hb]

theorem reesMap_eq_iff (K : Set A) (a b : A) :
    reesMap K a = reesMap K b ↔ a = b ∨ (a ∈ K ∧ b ∈ K) := by
  rw [← mask_eq_iff K a b]
  constructor
  · intro h
    exact congrArg Subtype.val h
  · intro h
    exact Subtype.ext h

noncomputable def reesMul (T : Table A) (K : Set A) (hi : ProperIdeal T K)
    (x y : ReesCarrier K) : ReesCarrier K :=
  ⟨quotientMul T K x.val y.val, by
    obtain ⟨a, ha⟩ := x.property
    obtain ⟨b, hb⟩ := y.property
    exact ⟨T.mul a b, by rw [← ha, ← hb, quotient_mul_mask T K hi]⟩⟩

theorem reesMul_map (T : Table A) (K : Set A) (hi : ProperIdeal T K) (a b : A) :
    reesMul T K hi (reesMap K a) (reesMap K b) = reesMap K (T.mul a b) :=
  Subtype.ext (quotient_mul_mask T K hi a b)

noncomputable def reesTable (T : Table A) (K : Set A) (hi : ProperIdeal T K) :
    Table (ReesCarrier K) where
  mul := reesMul T K hi
  one := reesMap K T.one
  assoc := by
    intro x y z
    obtain ⟨a, rfl⟩ := reesMap_surjective K x
    obtain ⟨b, rfl⟩ := reesMap_surjective K y
    obtain ⟨c, rfl⟩ := reesMap_surjective K z
    simp only [reesMul_map, T.assoc]
  one_mul := by
    intro x
    obtain ⟨a, rfl⟩ := reesMap_surjective K x
    simp only [reesMul_map, T.one_mul]
  mul_one := by
    intro x
    obtain ⟨a, rfl⟩ := reesMap_surjective K x
    simp only [reesMul_map, T.mul_one]

noncomputable def reesZero (T : Table A) (K : Set A) (hi : ProperIdeal T K) :
    ReesCarrier K := ⟨none, by
  classical
  obtain ⟨a, ha⟩ := hi.1
  exact ⟨a, by simp [mask, ha]⟩⟩

theorem reesMap_eq_zero (T : Table A) (K : Set A) (hi : ProperIdeal T K) (a : A) :
    reesMap K a = reesZero T K hi ↔ a ∈ K := by
  classical
  constructor
  · intro he
    have h : mask K a = none := congrArg Subtype.val he
    by_contra hn
    simp [mask, hn] at h
  · intro ha
    apply Subtype.ext
    change mask K a = none
    simp [mask, ha]

theorem rees_zero_absorbs (T : Table A) (K : Set A) (hi : ProperIdeal T K)
    (x : ReesCarrier K) :
    reesMul T K hi (reesZero T K hi) x = reesZero T K hi ∧
    reesMul T K hi x (reesZero T K hi) = reesZero T K hi := by
  constructor <;> apply Subtype.ext
  · cases x.val <;> rfl
  · change quotientMul T K x.val none = none
    cases x.val <;> rfl

theorem masked_iff_reesTable_eq (T U : Table A) (K : Set A)
    (ht : ProperIdeal T K) (hu : ProperIdeal U K) :
    (∀ a b, mask K (T.mul a b) = mask K (U.mul a b)) ↔
      reesTable T K ht = reesTable U K hu := by
  constructor
  · intro h
    apply table_eq_of_mul_eq
    intro x y
    obtain ⟨a, rfl⟩ := reesMap_surjective K x
    obtain ⟨b, rfl⟩ := reesMap_surjective K y
    change reesMul T K ht (reesMap K a) (reesMap K b) =
      reesMul U K hu (reesMap K a) (reesMap K b)
    rw [reesMul_map, reesMul_map]
    exact Subtype.ext (h a b)
  · intro h a b
    have he := congrArg (fun Q : Table (ReesCarrier K) =>
      Q.mul (reesMap K a) (reesMap K b)) h
    change reesMul T K ht (reesMap K a) (reesMap K b) =
      reesMul U K hu (reesMap K a) (reesMap K b) at he
    rw [reesMul_map, reesMul_map] at he
    exact congrArg Subtype.val he

end P03
