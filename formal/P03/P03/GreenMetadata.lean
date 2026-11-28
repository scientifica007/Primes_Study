import P03.GreenBasics
import P03.ReesBridge

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u
variable {A : Type u}

theorem rightIdeal_mem_iff_subset (T : Table A) (x y : A) :
    x ∈ rightIdeal T y ↔ rightIdeal T x ⊆ rightIdeal T y := by
  constructor
  · rintro ⟨a,ha⟩ z ⟨b,hb⟩
    exact ⟨T.mul a b, by rw [← T.assoc,ha,hb]⟩
  · intro h
    exact h (rightIdeal_self T x)

theorem leftIdeal_mem_iff_subset (T : Table A) (x y : A) :
    x ∈ leftIdeal T y ↔ leftIdeal T x ⊆ leftIdeal T y := by
  constructor
  · rintro ⟨a,ha⟩ z ⟨b,hb⟩
    exact ⟨T.mul b a, by rw [T.assoc,ha,hb]⟩
  · intro h
    exact h (leftIdeal_self T x)

theorem greenR_iff_witness (T : Table A) (x y : A) :
    GreenR T x y ↔ ∃ a b, T.mul x a = y ∧ T.mul y b = x := by
  constructor
  · intro h
    change rightIdeal T x = rightIdeal T y at h
    obtain ⟨a,ha⟩ : y ∈ rightIdeal T x := h.symm ▸ rightIdeal_self T y
    obtain ⟨b,hb⟩ : x ∈ rightIdeal T y := h ▸ rightIdeal_self T x
    exact ⟨a,b,ha,hb⟩
  · rintro ⟨a,b,ha,hb⟩
    exact Set.Subset.antisymm
      ((rightIdeal_mem_iff_subset T x y).mp ⟨b,hb⟩)
      ((rightIdeal_mem_iff_subset T y x).mp ⟨a,ha⟩)

theorem greenL_iff_witness (T : Table A) (x y : A) :
    GreenL T x y ↔ ∃ a b, T.mul a x = y ∧ T.mul b y = x := by
  constructor
  · intro h
    change leftIdeal T x = leftIdeal T y at h
    obtain ⟨a,ha⟩ : y ∈ leftIdeal T x := h.symm ▸ leftIdeal_self T y
    obtain ⟨b,hb⟩ : x ∈ leftIdeal T y := h ▸ leftIdeal_self T x
    exact ⟨a,b,ha,hb⟩
  · rintro ⟨a,b,ha,hb⟩
    exact Set.Subset.antisymm
      ((leftIdeal_mem_iff_subset T x y).mp ⟨b,hb⟩)
      ((leftIdeal_mem_iff_subset T y x).mp ⟨a,ha⟩)

theorem regular_left_idempotent (T : Table A) (x : A) (hx : Regular T x) :
    ∃ e, Idempotent T e ∧ GreenR T e x ∧ T.mul e x = x := by
  obtain ⟨u,hu⟩ := hx
  let e := T.mul x u
  have he : T.mul e x = x := hu
  refine ⟨e, ?_, ?_, he⟩
  · change T.mul (T.mul x u) (T.mul x u) = T.mul x u
    rw [← T.assoc,hu]
  · exact (greenR_iff_witness T e x).mpr ⟨x,u,he,rfl⟩

theorem regular_right_idempotent (T : Table A) (x : A) (hx : Regular T x) :
    ∃ e, Idempotent T e ∧ GreenL T e x ∧ T.mul x e = x := by
  obtain ⟨u,hu⟩ := hx
  let e := T.mul u x
  have he : T.mul x e = x := (T.assoc x u x).symm.trans hu
  refine ⟨e, ?_, ?_, he⟩
  · change T.mul (T.mul u x) (T.mul u x) = T.mul u x
    rw [T.assoc, ← T.assoc x u x, hu]
  · exact (greenL_iff_witness T e x).mpr ⟨x,u,he,rfl⟩

theorem regular_J_idempotent (T : Table A) (x : A) (hx : Regular T x) :
    ∃ e, Idempotent T e ∧ GreenJ T e x ∧ T.mul e x = x := by
  obtain ⟨e,he,hr,hx'⟩ := regular_left_idempotent T x hx
  exact ⟨e,he,greenR_implies_J T hr,hx'⟩

theorem idempotent_regular (T : Table A) (e : A) (he : Idempotent T e) :
    Regular T e := ⟨T.one, by rw [T.mul_one]; exact he⟩

theorem regular_iff_J_idempotent [Fintype A] (T : Table A) (x : A) :
    Regular T x ↔ ∃ e, GreenJ T e x ∧ Idempotent T e := by
  constructor
  · intro hx
    obtain ⟨e,he,hj,_⟩ := regular_J_idempotent T x hx
    exact ⟨e,hj,he⟩
  · rintro ⟨e,hj,he⟩
    exact (regular_greenJ_iff T hj).mp (idempotent_regular T e he)

theorem unit_iff_rightIdeal_univ [Fintype A] (T : Table A) (x : A) :
    UnitLabel T x ↔ rightIdeal T x = Set.univ := by
  constructor
  · rintro ⟨y,hy,_⟩
    apply Set.eq_univ_of_forall
    intro z
    exact ⟨T.mul y z, by rw [← T.assoc,hy,T.one_mul]⟩
  · intro h
    have hm : T.one ∈ rightIdeal T x := h.symm ▸ Set.mem_univ T.one
    obtain ⟨y,hy⟩ := hm
    have hsurj : Function.Surjective (T.mul x) := by
      intro z
      exact ⟨T.mul y z, by rw [← T.assoc,hy,T.one_mul]⟩
    have hinj : Function.Injective (T.mul x) :=
      Finite.injective_iff_surjective.mpr hsurj
    refine ⟨y,hy,hinj ?_⟩
    rw [← T.assoc,hy,T.one_mul,T.mul_one]

theorem units_determined [Fintype A] (T U : Table A)
    (he : ∀ x, rightIdeal T x = rightIdeal U x) (x : A) :
    UnitLabel T x ↔ UnitLabel U x := by
  rw [unit_iff_rightIdeal_univ,unit_iff_rightIdeal_univ,he x]

theorem mask_triple_eq (T U : Table A) (K : Set A)
    (ht : ProperIdeal T K) (hu : ProperIdeal U K)
    (he : ∀ a b, mask K (T.mul a b) = mask K (U.mul a b))
    (a b c : A) :
    mask K (T.mul (T.mul a b) c) = mask K (U.mul (U.mul a b) c) := by
  have hq := (masked_iff_reesTable_eq T U K ht hu).mp he
  have htr := congrArg (fun Q : Table (ReesCarrier K) =>
    Q.mul (Q.mul (reesMap K a) (reesMap K b)) (reesMap K c)) hq
  change reesMul T K ht (reesMul T K ht (reesMap K a) (reesMap K b)) (reesMap K c) =
    reesMul U K hu (reesMul U K hu (reesMap K a) (reesMap K b)) (reesMap K c) at htr
  simp only [reesMul_map] at htr
  exact congrArg Subtype.val htr

theorem regular_iff_exterior_quotient (T : Table A) (K : Set A)
    (ht : ProperIdeal T K) (x : A) (hx : x ∉ K) :
    Regular T x ↔ Regular (reesTable T K ht) (reesMap K x) := by
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨reesMap K u, ?_⟩
    change reesMul T K ht (reesMul T K ht (reesMap K x) (reesMap K u)) (reesMap K x) =
      reesMap K x
    simp only [reesMul_map,hu]
  · rintro ⟨v,hv⟩
    obtain ⟨u,rfl⟩ := reesMap_surjective K v
    change reesMul T K ht (reesMul T K ht (reesMap K x) (reesMap K u)) (reesMap K x) =
      reesMap K x at hv
    simp only [reesMul_map] at hv
    rcases (reesMap_eq_iff K _ x).mp hv with he | hi
    · exact ⟨u,he⟩
    · exact False.elim (hx hi.2)

theorem regular_interior_determined (T U : Table A) (K : Set A)
    (he : ∀ a b, a ∈ K ∨ b ∈ K → T.mul a b = U.mul a b)
    (x : A) (hx : x ∈ K) :
    Regular T x ↔ Regular U x := by
  have he' : ∀ u, T.mul (T.mul x u) x = U.mul (U.mul x u) x := by
    intro u
    rw [he (T.mul x u) x (Or.inr hx),he x u (Or.inl hx)]
  constructor
  · rintro ⟨u,hu'⟩
    exact ⟨u,(he' u).symm.trans hu'⟩
  · rintro ⟨u,hu'⟩
    exact ⟨u,(he' u).trans hu'⟩

theorem reduced_regularity_determined [Fintype A] (T U : Table A) (K : Set A)
    (r L : Nat) (he : SameReduced K r L T U) (x : A) :
    Regular T x ↔ Regular U x := by
  obtain ⟨ht,hu,hmask,hprod,_,_,_,_⟩ := he
  by_cases hx : x ∈ K
  · exact regular_interior_determined T U K hprod x hx
  · rw [regular_iff_exterior_quotient T K ht x hx,
      regular_iff_exterior_quotient U K hu x hx,
      (masked_iff_reesTable_eq T U K ht hu).mp hmask]

theorem reduced_units_determined [Fintype A] (T U : Table A) (K : Set A)
    (r L : Nat) (he : SameReduced K r L T U) (x : A) :
    UnitLabel T x ↔ UnitLabel U x := by
  obtain ⟨_,_,_,_,hlr,_,_,_⟩ := he
  exact units_determined T U (fun y => (hlr y).2) x

theorem reduced_green_determined [Fintype A] (T U : Table A) (K : Set A)
    (r L : Nat) (he : SameReduced K r L T U) (x y : A) :
    (GreenL T x y ↔ GreenL U x y) ∧
    (GreenR T x y ↔ GreenR U x y) ∧
    (GreenJ T x y ↔ GreenJ U x y) ∧
    (GreenH T x y ↔ GreenH U x y) ∧
    (JLe T x y ↔ JLe U x y) := by
  obtain ⟨_,_,_,_,hlr,_,_,_⟩ := he
  have hj := twoSidedIdeal_determined T U hlr
  unfold GreenH
  simp only [GreenL, GreenR, GreenJ, JLe, (hlr x).1, (hlr y).1,
    (hlr x).2, (hlr y).2, hj x, hj y, iff_self, and_self]

end P03
