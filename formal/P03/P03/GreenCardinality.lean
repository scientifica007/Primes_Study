import P03.GreenMetadata

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u
variable {A : Type u}

abbrev LClass (T : Table A) (x : A) := {z : A // GreenL T z x}
abbrev RClass (T : Table A) (x : A) := {z : A // GreenR T z x}
abbrev JClass (T : Table A) (x : A) := {z : A // GreenJ T z x}
abbrev HClass (T : Table A) (x : A) := {z : A // GreenH T z x}

/-- Right multiplication transports a whole L-class and preserves the R-class
    of each element. Its inverse is the specified reverse multiplier. -/
theorem green_right_translate (T : Table A) (x y a b z : A)
    (ha : T.mul x a = y) (hb : T.mul y b = x) (hz : GreenL T z x) :
    GreenL T (T.mul z a) y ∧ GreenR T (T.mul z a) z ∧
    T.mul (T.mul z a) b = z := by
  obtain ⟨p,q,hp,hq⟩ := (greenL_iff_witness T x z).mp ((greenL_equivalence T).symm hz)
  have hpy : T.mul p y = T.mul z a := by rw [← ha,← T.assoc,hp]
  have hqy : T.mul q (T.mul z a) = y := by rw [← T.assoc,hq,ha]
  have hback : T.mul (T.mul z a) b = z := by
    calc
      T.mul (T.mul z a) b = T.mul p (T.mul (T.mul x a) b) := by
        rw [← hp]
        simp only [T.assoc]
      _ = z := by rw [ha,hb,hp]
  exact ⟨(greenL_iff_witness T (T.mul z a) y).mpr ⟨q,p,hqy,hpy⟩,
    (greenR_iff_witness T (T.mul z a) z).mpr ⟨b,a,hback,rfl⟩,hback⟩

/-- Dual transport by left multiplication. -/
theorem green_left_translate (T : Table A) (x y a b z : A)
    (ha : T.mul a x = y) (hb : T.mul b y = x) (hz : GreenR T z x) :
    GreenR T (T.mul a z) y ∧ GreenL T (T.mul a z) z ∧
    T.mul b (T.mul a z) = z := by
  obtain ⟨p,q,hp,hq⟩ := (greenR_iff_witness T x z).mp ((greenR_equivalence T).symm hz)
  have hyp : T.mul y p = T.mul a z := by rw [← ha,T.assoc,hp]
  have hyq : T.mul (T.mul a z) q = y := by rw [T.assoc,hq,ha]
  have hback : T.mul b (T.mul a z) = z := by
    calc
      T.mul b (T.mul a z) = T.mul (T.mul b (T.mul a x)) p := by
        rw [← hp]
        simp only [T.assoc]
      _ = z := by rw [ha,hb,hp]
  exact ⟨(greenR_iff_witness T (T.mul a z) y).mpr ⟨q,p,hyq,hyp⟩,
    (greenL_iff_witness T (T.mul a z) z).mpr ⟨b,a,hback,rfl⟩,hback⟩

theorem greenL_equiv_of_R (T : Table A) (x y : A) (hxy : GreenR T x y) :
    Nonempty (LClass T x ≃ LClass T y) := by
  obtain ⟨a,b,ha,hb⟩ := (greenR_iff_witness T x y).mp hxy
  exact ⟨{
    toFun := fun z => ⟨T.mul z.val a,(green_right_translate T x y a b z.val ha hb z.property).1⟩
    invFun := fun z => ⟨T.mul z.val b,(green_right_translate T y x b a z.val hb ha z.property).1⟩
    left_inv := fun z => Subtype.ext (green_right_translate T x y a b z.val ha hb z.property).2.2
    right_inv := fun z => Subtype.ext (green_right_translate T y x b a z.val hb ha z.property).2.2
  }⟩

theorem greenR_equiv_of_L (T : Table A) (x y : A) (hxy : GreenL T x y) :
    Nonempty (RClass T x ≃ RClass T y) := by
  obtain ⟨a,b,ha,hb⟩ := (greenL_iff_witness T x y).mp hxy
  exact ⟨{
    toFun := fun z => ⟨T.mul a z.val,(green_left_translate T x y a b z.val ha hb z.property).1⟩
    invFun := fun z => ⟨T.mul b z.val,(green_left_translate T y x b a z.val hb ha z.property).1⟩
    left_inv := fun z => Subtype.ext (green_left_translate T x y a b z.val ha hb z.property).2.2
    right_inv := fun z => Subtype.ext (green_left_translate T y x b a z.val hb ha z.property).2.2
  }⟩

theorem greenH_equiv_of_R (T : Table A) (x y : A) (hxy : GreenR T x y) :
    Nonempty (HClass T x ≃ HClass T y) := by
  obtain ⟨a,b,ha,hb⟩ := (greenR_iff_witness T x y).mp hxy
  let f : HClass T x → HClass T y := fun z =>
    let h := green_right_translate T x y a b z.val ha hb z.property.1
    ⟨T.mul z.val a,⟨h.1,(greenR_equivalence T).trans h.2.1
      ((greenR_equivalence T).trans z.property.2 hxy)⟩⟩
  let g : HClass T y → HClass T x := fun z =>
    let h := green_right_translate T y x b a z.val hb ha z.property.1
    ⟨T.mul z.val b,⟨h.1,(greenR_equivalence T).trans h.2.1
      ((greenR_equivalence T).trans z.property.2 ((greenR_equivalence T).symm hxy))⟩⟩
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := fun z => Subtype.ext (green_right_translate T x y a b z.val ha hb z.property.1).2.2
    right_inv := fun z => Subtype.ext (green_right_translate T y x b a z.val hb ha z.property.1).2.2
  }⟩

theorem greenH_equiv_of_L (T : Table A) (x y : A) (hxy : GreenL T x y) :
    Nonempty (HClass T x ≃ HClass T y) := by
  obtain ⟨a,b,ha,hb⟩ := (greenL_iff_witness T x y).mp hxy
  let f : HClass T x → HClass T y := fun z =>
    let h := green_left_translate T x y a b z.val ha hb z.property.2
    ⟨T.mul a z.val,⟨(greenL_equivalence T).trans h.2.1
      ((greenL_equivalence T).trans z.property.1 hxy),h.1⟩⟩
  let g : HClass T y → HClass T x := fun z =>
    let h := green_left_translate T y x b a z.val hb ha z.property.2
    ⟨T.mul b z.val,⟨(greenL_equivalence T).trans h.2.1
      ((greenL_equivalence T).trans z.property.1 ((greenL_equivalence T).symm hxy)),h.1⟩⟩
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := fun z => Subtype.ext (green_left_translate T x y a b z.val ha hb z.property.2).2.2
    right_inv := fun z => Subtype.ext (green_left_translate T y x b a z.val hb ha z.property.2).2.2
  }⟩

/-- Equivalence of the two descriptions of one equivalence class. -/
def sameClassEquiv (R : A → A → Prop) (hR : Equivalence R) {x y : A}
    (hxy : R x y) : {z : A // R z x} ≃ {z : A // R z y} where
  toFun z := ⟨z.val,hR.trans z.property hxy⟩
  invFun z := ⟨z.val,hR.trans z.property (hR.symm hxy)⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem greenL_equiv_of_J [Fintype A] (T : Table A) (x y : A)
    (hxy : GreenJ T x y) : Nonempty (LClass T x ≃ LClass T y) := by
  obtain ⟨z,hl,hr⟩ := (greenD_iff_J T x y).mpr hxy
  obtain ⟨e⟩ := greenL_equiv_of_R T z y hr
  exact ⟨(sameClassEquiv (GreenL T) (greenL_equivalence T) hl).trans e⟩

theorem greenR_equiv_of_J [Fintype A] (T : Table A) (x y : A)
    (hxy : GreenJ T x y) : Nonempty (RClass T x ≃ RClass T y) := by
  obtain ⟨z,hl,hr⟩ := (greenD_iff_J T x y).mpr hxy
  obtain ⟨e⟩ := greenR_equiv_of_L T x z hl
  exact ⟨e.trans (sameClassEquiv (GreenR T) (greenR_equivalence T) hr)⟩

theorem greenH_equiv_of_J [Fintype A] (T : Table A) (x y : A)
    (hxy : GreenJ T x y) : Nonempty (HClass T x ≃ HClass T y) := by
  obtain ⟨z,hl,hr⟩ := (greenD_iff_J T x y).mpr hxy
  obtain ⟨e⟩ := greenH_equiv_of_L T x z hl
  obtain ⟨f⟩ := greenH_equiv_of_R T z y hr
  exact ⟨e.trans f⟩

/-- Every L/R intersection in a common J-class is nonempty. -/
theorem green_rectangular [Fintype A] (T : Table A) (x y : A)
    (hxy : GreenJ T x y) : ∃ z, GreenL T z x ∧ GreenR T z y := by
  obtain ⟨z,hl,hr⟩ := (greenD_iff_J T x y).mpr hxy
  exact ⟨z,(greenL_equivalence T).symm hl,hr⟩

abbrev GreenCell (T : Table A) (x y : A) :=
  {z : A // GreenL T z x ∧ GreenR T z y}

theorem greenCell_equiv_H [Fintype A] (T : Table A) (x y : A)
    (hxy : GreenJ T x y) : Nonempty (GreenCell T x y ≃ HClass T x) := by
  obtain ⟨z,hl,hr⟩ := green_rectangular T x y hxy
  let e : GreenCell T x y ≃ HClass T z := {
    toFun := fun w => ⟨w.val,⟨(greenL_equivalence T).trans w.property.1
      ((greenL_equivalence T).symm hl),(greenR_equivalence T).trans w.property.2
      ((greenR_equivalence T).symm hr)⟩⟩
    invFun := fun w => ⟨w.val,⟨(greenL_equivalence T).trans w.property.1 hl,
      (greenR_equivalence T).trans w.property.2 hr⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  obtain ⟨f⟩ := greenH_equiv_of_J T z x (greenL_implies_J T hl)
  exact ⟨e.trans f⟩

/-- A dependent product with mutually equivalent fibres can be trivialized. -/
def sigmaUniformEquiv {X : Type u} {Y : Type u} {F : X → Type u}
    (e : ∀ x, F x ≃ Y) : (Sigma F) ≃ (X × Y) where
  toFun z := (z.1,e z.1 z.2)
  invFun z := ⟨z.1,(e z.1).symm z.2⟩
  left_inv := by
    rintro ⟨x,y⟩
    simp
  right_inv := by
    rintro ⟨x,y⟩
    simp

/-- Swap the two coordinates of the incidence relation between L(x)
    and elements R-related to its members. -/
def greenIncidenceEquiv (T : Table A) (x : A) :
    (Σ z : LClass T x, RClass T z.val) ≃
      (Σ w : JClass T x, GreenCell T x w.val) where
  toFun z := ⟨⟨z.2.val,(greenJ_equivalence T).trans
      (greenR_implies_J T z.2.property) (greenL_implies_J T z.1.property)⟩,
    ⟨z.1.val,⟨z.1.property,(greenR_equivalence T).symm z.2.property⟩⟩⟩
  invFun w := ⟨⟨w.2.val,w.2.property.1⟩,
    ⟨w.1.val,(greenR_equivalence T).symm w.2.property.2⟩⟩
  left_inv := by rintro ⟨⟨z,hz⟩,⟨w,hw⟩⟩; rfl
  right_inv := by rintro ⟨⟨w,hw⟩,⟨z,hz⟩⟩; rfl

/-- Exact combinatorial bijection underlying the class-size identity. -/
theorem green_product_equiv [Fintype A] (T : Table A) (x : A) :
    Nonempty ((LClass T x × RClass T x) ≃ (JClass T x × HClass T x)) := by
  classical
  let e : ∀ z : LClass T x, RClass T z.val ≃ RClass T x :=
    fun z => Classical.choice (greenR_equiv_of_L T z.val x z.property)
  let f : ∀ w : JClass T x, GreenCell T x w.val ≃ HClass T x :=
    fun w => Classical.choice (greenCell_equiv_H T x w.val
      ((greenJ_equivalence T).symm w.property))
  exact ⟨(sigmaUniformEquiv e).symm.trans
    ((greenIncidenceEquiv T x).trans (sigmaUniformEquiv f))⟩

theorem green_class_size_identity [Fintype A] (T : Table A) (x : A) :
    Nat.card (LClass T x) * Nat.card (RClass T x) =
      Nat.card (JClass T x) * Nat.card (HClass T x) := by
  obtain ⟨e⟩ := green_product_equiv T x
  have he := Nat.card_congr e
  simpa only [Nat.card_prod] using he

theorem green_class_sizes_constant [Fintype A] (T : Table A) (x y : A)
    (hxy : GreenJ T x y) :
    Nat.card (LClass T x) = Nat.card (LClass T y) ∧
    Nat.card (RClass T x) = Nat.card (RClass T y) ∧
    Nat.card (HClass T x) = Nat.card (HClass T y) := by
  obtain ⟨e⟩ := greenL_equiv_of_J T x y hxy
  obtain ⟨f⟩ := greenR_equiv_of_J T x y hxy
  obtain ⟨g'⟩ := greenH_equiv_of_J T x y hxy
  exact ⟨Nat.card_congr e,Nat.card_congr f,Nat.card_congr g'⟩

end P03
