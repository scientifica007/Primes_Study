import P03.OracleModel

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u
variable {A : Type u}

/-- Green relations on the explicit labelled monoid table. -/
def GreenL (T : Table A) (x y : A) : Prop := leftIdeal T x = leftIdeal T y
def GreenR (T : Table A) (x y : A) : Prop := rightIdeal T x = rightIdeal T y
def GreenJ (T : Table A) (x y : A) : Prop := twoSidedIdeal T x = twoSidedIdeal T y
def GreenH (T : Table A) (x y : A) : Prop := GreenL T x y ∧ GreenR T x y
def GreenD (T : Table A) (x y : A) : Prop := ∃ z, GreenL T x z ∧ GreenR T z y
def JLe (T : Table A) (x y : A) : Prop := twoSidedIdeal T x ⊆ twoSidedIdeal T y

theorem greenL_equivalence (T : Table A) : Equivalence (GreenL T) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem greenR_equivalence (T : Table A) : Equivalence (GreenR T) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem greenJ_equivalence (T : Table A) : Equivalence (GreenJ T) :=
  ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

theorem greenH_equivalence (T : Table A) : Equivalence (GreenH T) :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h => ⟨h.1.symm,h.2.symm⟩,
    fun h₁ h₂ => ⟨h₁.1.trans h₂.1,h₁.2.trans h₂.2⟩⟩

theorem leftIdeal_self (T : Table A) (x : A) : x ∈ leftIdeal T x :=
  ⟨T.one, T.one_mul x⟩

theorem rightIdeal_self (T : Table A) (x : A) : x ∈ rightIdeal T x :=
  ⟨T.one, T.mul_one x⟩

theorem twoSidedIdeal_self (T : Table A) (x : A) : x ∈ twoSidedIdeal T x :=
  ⟨T.one, T.one, by rw [T.one_mul, T.mul_one]⟩

theorem jLe_iff_mem (T : Table A) (x y : A) :
    JLe T x y ↔ x ∈ twoSidedIdeal T y := by
  constructor
  · intro h
    exact h (twoSidedIdeal_self T x)
  · rintro ⟨p, q, hpq⟩ z ⟨a,b,hz⟩
    refine ⟨T.mul a p, T.mul q b, ?_⟩
    calc
      T.mul (T.mul (T.mul a p) y) (T.mul q b) =
          T.mul (T.mul a (T.mul (T.mul p y) q)) b := by simp only [T.assoc]
      _ = z := by rw [hpq, hz]

theorem greenJ_iff_mutual (T : Table A) (x y : A) :
    GreenJ T x y ↔ JLe T x y ∧ JLe T y x := by
  constructor
  · intro h
    change twoSidedIdeal T x = twoSidedIdeal T y at h
    change twoSidedIdeal T x ⊆ twoSidedIdeal T y ∧
      twoSidedIdeal T y ⊆ twoSidedIdeal T x
    exact ⟨fun _ hz => h ▸ hz, fun _ hz => h.symm ▸ hz⟩
  · rintro ⟨hxy,hyx⟩
    exact Set.Subset.antisymm hxy hyx

theorem jLe_mul_left (T : Table A) (x y : A) : JLe T (T.mul x y) x :=
  (jLe_iff_mem T _ _).mpr ⟨T.one, y, by rw [T.one_mul]⟩

theorem jLe_mul_right (T : Table A) (x y : A) : JLe T (T.mul x y) y :=
  (jLe_iff_mem T _ _).mpr ⟨x, T.one, by rw [T.mul_one]⟩

theorem rightIdeal_mul_subset (T : Table A) (x y : A) :
    rightIdeal T (T.mul x y) ⊆ rightIdeal T x := by
  rintro z ⟨b,hb⟩
  exact ⟨T.mul y b, (T.assoc x y b).symm.trans hb⟩

theorem leftIdeal_mul_subset (T : Table A) (x y : A) :
    leftIdeal T (T.mul x y) ⊆ leftIdeal T y := by
  rintro z ⟨a,ha⟩
  exact ⟨T.mul a x, (T.assoc a x y).trans ha⟩

/-- The supplied one-sided ideals determine each two-sided ideal. -/
theorem twoSidedIdeal_iff_union (T : Table A) (x z : A) :
    z ∈ twoSidedIdeal T x ↔ ∃ y ∈ leftIdeal T x, z ∈ rightIdeal T y := by
  constructor
  · rintro ⟨a,b,hab⟩
    exact ⟨T.mul a x, ⟨a,rfl⟩, ⟨b,hab⟩⟩
  · rintro ⟨y,⟨a,ha⟩,b,hb⟩
    exact ⟨a,b,by rw [ha,hb]⟩

theorem twoSidedIdeal_determined (T U : Table A)
    (he : ∀ x, leftIdeal T x = leftIdeal U x ∧ rightIdeal T x = rightIdeal U x)
    (x : A) : twoSidedIdeal T x = twoSidedIdeal U x := by
  ext z
  rw [twoSidedIdeal_iff_union, twoSidedIdeal_iff_union]
  constructor
  · rintro ⟨y,hy,hz⟩
    exact ⟨y, (he x).1 ▸ hy, (he y).2 ▸ hz⟩
  · rintro ⟨y,hy,hz⟩
    exact ⟨y, (he x).1.symm ▸ hy, (he y).2.symm ▸ hz⟩

theorem greenL_implies_J (T : Table A) {x y : A} (he : GreenL T x y) :
    GreenJ T x y := by
  change leftIdeal T x = leftIdeal T y at he
  ext z
  rw [twoSidedIdeal_iff_union, twoSidedIdeal_iff_union, he]

theorem greenR_implies_J (T : Table A) {x y : A} (he : GreenR T x y) :
    GreenJ T x y := by
  change rightIdeal T x = rightIdeal T y at he
  have hx : x ∈ rightIdeal T y := he ▸ rightIdeal_self T x
  have hy : y ∈ rightIdeal T x := he.symm ▸ rightIdeal_self T y
  obtain ⟨p,hp⟩ := hx
  obtain ⟨q,hq⟩ := hy
  apply (greenJ_iff_mutual T x y).mpr
  exact ⟨(jLe_iff_mem T x y).mpr ⟨T.one,p,by rw [T.one_mul,hp]⟩,
    (jLe_iff_mem T y x).mpr ⟨T.one,q,by rw [T.one_mul,hq]⟩⟩

noncomputable def idealFinset [Fintype A] (S : Set A) : Finset A := by
  classical
  exact Finset.univ.filter (fun a => a ∈ S)

theorem mem_idealFinset [Fintype A] (S : Set A) (a : A) :
    a ∈ idealFinset S ↔ a ∈ S := by
  classical
  simp [idealFinset]

/-- Finite-set cardinality proof of right stability. -/
theorem green_right_stability [Fintype A] (T : Table A) (x y : A)
    (hj : GreenJ T (T.mul x y) x) : GreenR T (T.mul x y) x := by
  classical
  let X := idealFinset (rightIdeal T x)
  let Y := idealFinset (rightIdeal T (T.mul x y))
  have hYX : Y ⊆ X := by
    intro z hz
    apply (mem_idealFinset _ _).mpr
    exact rightIdeal_mul_subset T x y ((mem_idealFinset _ _).mp hz)
  have hx : x ∈ twoSidedIdeal T (T.mul x y) := by
    change twoSidedIdeal T (T.mul x y) = twoSidedIdeal T x at hj
    rw [hj]
    exact twoSidedIdeal_self T x
  obtain ⟨p,q,hpq⟩ := hx
  have hXI : X ⊆ Y.image (T.mul p) := by
    intro z hz
    obtain ⟨b,hb⟩ := (mem_idealFinset (rightIdeal T x) z).mp hz
    apply Finset.mem_image.mpr
    refine ⟨T.mul (T.mul x y) (T.mul q b), ?_, ?_⟩
    · exact (mem_idealFinset _ _).mpr ⟨T.mul q b,rfl⟩
    · calc
        T.mul p (T.mul (T.mul x y) (T.mul q b)) =
          T.mul (T.mul (T.mul p (T.mul x y)) q) b := by simp only [T.assoc]
        _ = z := by rw [hpq,hb]
  have hc : X.card ≤ Y.card :=
    (Finset.card_le_card hXI).trans (Finset.card_image_le)
  have he : Y = X := Finset.eq_of_subset_of_card_le hYX hc
  change rightIdeal T (T.mul x y) = rightIdeal T x
  ext z
  rw [← mem_idealFinset (rightIdeal T (T.mul x y)) z,
    ← mem_idealFinset (rightIdeal T x) z]
  change z ∈ Y ↔ z ∈ X
  rw [he]

/-- Dual finite-set cardinality proof of left stability. -/
theorem green_left_stability [Fintype A] (T : Table A) (x y : A)
    (hj : GreenJ T (T.mul x y) y) : GreenL T (T.mul x y) y := by
  classical
  let X := idealFinset (leftIdeal T y)
  let Y := idealFinset (leftIdeal T (T.mul x y))
  have hYX : Y ⊆ X := by
    intro z hz
    apply (mem_idealFinset _ _).mpr
    exact leftIdeal_mul_subset T x y ((mem_idealFinset _ _).mp hz)
  have hy : y ∈ twoSidedIdeal T (T.mul x y) := by
    change twoSidedIdeal T (T.mul x y) = twoSidedIdeal T y at hj
    rw [hj]
    exact twoSidedIdeal_self T y
  obtain ⟨p,q,hpq⟩ := hy
  have hXI : X ⊆ Y.image (fun a => T.mul a q) := by
    intro z hz
    obtain ⟨b,hb⟩ := (mem_idealFinset (leftIdeal T y) z).mp hz
    apply Finset.mem_image.mpr
    refine ⟨T.mul (T.mul b p) (T.mul x y), ?_, ?_⟩
    · exact (mem_idealFinset _ _).mpr ⟨T.mul b p,rfl⟩
    · calc
        T.mul (T.mul (T.mul b p) (T.mul x y)) q =
          T.mul b (T.mul (T.mul p (T.mul x y)) q) := by simp only [T.assoc]
        _ = z := by rw [hpq,hb]
  have hc : X.card ≤ Y.card :=
    (Finset.card_le_card hXI).trans (Finset.card_image_le)
  have he : Y = X := Finset.eq_of_subset_of_card_le hYX hc
  change leftIdeal T (T.mul x y) = leftIdeal T y
  ext z
  rw [← mem_idealFinset (leftIdeal T (T.mul x y)) z,
    ← mem_idealFinset (leftIdeal T y) z]
  change z ∈ Y ↔ z ∈ X
  rw [he]

theorem greenD_iff_J [Fintype A] (T : Table A) (x y : A) :
    GreenD T x y ↔ GreenJ T x y := by
  constructor
  · rintro ⟨z,hl,hr⟩
    exact (greenJ_equivalence T).trans (greenL_implies_J T hl) (greenR_implies_J T hr)
  · intro hj
    have hm := (greenJ_iff_mutual T x y).mp hj
    obtain ⟨p,q,hpq⟩ := (jLe_iff_mem T x y).mp hm.1
    let z := T.mul y q
    have hx : T.mul p z = x := (T.assoc p y q).symm.trans hpq
    have hxz : JLe T x z := by
      rw [← hx]
      exact jLe_mul_right T p z
    have hzy : JLe T z y := jLe_mul_left T y q
    have hJzy : GreenJ T z y := (greenJ_iff_mutual T z y).mpr
      ⟨hzy, fun _ hmem => hxz (hm.2 hmem)⟩
    have hJxz : GreenJ T x z := (greenJ_iff_mutual T x z).mpr
      ⟨hxz, fun _ hmem => hm.2 (hzy hmem)⟩
    refine ⟨z, ?_, green_right_stability T y q hJzy⟩
    rw [← hx] at hJxz ⊢
    exact green_left_stability T p z hJxz

theorem regular_of_greenL (T : Table A) {x y : A}
    (hl : GreenL T x y) (hr : Regular T x) : Regular T y := by
  change leftIdeal T x = leftIdeal T y at hl
  have hx : x ∈ leftIdeal T y := hl ▸ leftIdeal_self T x
  have hy : y ∈ leftIdeal T x := hl.symm ▸ leftIdeal_self T y
  obtain ⟨b,hb⟩ := hx
  obtain ⟨a,ha⟩ := hy
  obtain ⟨u,hu⟩ := hr
  refine ⟨T.mul u b, ?_⟩
  calc
    T.mul (T.mul y (T.mul u b)) y = T.mul (T.mul y u) (T.mul b y) := by simp only [T.assoc]
    _ = T.mul (T.mul (T.mul a x) u) x := by rw [hb,ha]
    _ = T.mul a (T.mul (T.mul x u) x) := by simp only [T.assoc]
    _ = y := by rw [hu,ha]

theorem regular_of_greenR (T : Table A) {x y : A}
    (he : GreenR T x y) (hr : Regular T x) : Regular T y := by
  change rightIdeal T x = rightIdeal T y at he
  have hx : x ∈ rightIdeal T y := he ▸ rightIdeal_self T x
  have hy : y ∈ rightIdeal T x := he.symm ▸ rightIdeal_self T y
  obtain ⟨b,hb⟩ := hx
  obtain ⟨a,ha⟩ := hy
  obtain ⟨u,hu⟩ := hr
  refine ⟨T.mul b u, ?_⟩
  calc
    T.mul (T.mul y (T.mul b u)) y = T.mul (T.mul (T.mul y b) u) y := by simp only [T.assoc]
    _ = T.mul (T.mul x u) (T.mul x a) := by rw [hb,ha]
    _ = T.mul (T.mul (T.mul x u) x) a := (T.assoc _ _ _).symm
    _ = y := by rw [hu,ha]

theorem regular_greenJ_iff [Fintype A] (T : Table A) {x y : A}
    (hj : GreenJ T x y) : Regular T x ↔ Regular T y := by
  obtain ⟨z,hl,hr⟩ := (greenD_iff_J T x y).mpr hj
  exact ⟨fun hx => regular_of_greenR T hr (regular_of_greenL T hl hx),
    fun hy => regular_of_greenL T ((greenL_equivalence T).symm hl)
      (regular_of_greenR T ((greenR_equivalence T).symm hr) hy)⟩

/-- An internal product in one finite J-class forces regularity. -/
theorem regular_of_internal_product [Fintype A] (T : Table A) (a b : A)
    (ha : GreenJ T (T.mul a b) a) (hb : GreenJ T (T.mul a b) b) :
    Regular T (T.mul a b) := by
  let t := T.mul a b
  have hr := green_right_stability T a b ha
  have hl := green_left_stability T a b hb
  change rightIdeal T t = rightIdeal T a at hr
  change leftIdeal T t = leftIdeal T b at hl
  have ha' : a ∈ rightIdeal T t := hr.symm ▸ rightIdeal_self T a
  have hb' : b ∈ leftIdeal T t := hl.symm ▸ leftIdeal_self T b
  obtain ⟨u,hu⟩ := ha'
  obtain ⟨v,hv⟩ := hb'
  refine ⟨T.mul u v, ?_⟩
  change T.mul (T.mul t (T.mul u v)) t = t
  calc
    T.mul (T.mul t (T.mul u v)) t = T.mul (T.mul t u) (T.mul v t) := by simp only [T.assoc]
    _ = t := by rw [hu,hv]

theorem nonregular_no_internal_product [Fintype A] (T : Table A) (a b : A)
    (ha : GreenJ T (T.mul a b) a) (hb : GreenJ T (T.mul a b) b)
    (hn : ¬ Regular T a) : False :=
  hn ((regular_greenJ_iff T ha).mp (regular_of_internal_product T a b ha hb))

end P03
