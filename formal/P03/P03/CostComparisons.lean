import P03.OracleCosts
import P03.MetadataBridge

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u v w
variable {A : Type u} {B : Type v} {C : Type w}

theorem solves_strong_of_reduced [Fintype A] (mode : QueryMode) (K : Set A)
    (r L : Nat) (T0 : Table A) (target : Table A → B) (k : Nat)
    (hs : Solves mode (ReducedFibre K r L T0) target k) :
    Solves mode (StrongFibre K r L T0) target k := by
  cases mode with
  | adaptive =>
    exact adaptive_restrict _ _ target k (fun _ ht => strong_implies_reduced ht) hs
  | nonadaptive =>
    exact nonadaptive_restrict _ _ target k (fun _ ht => strong_implies_reduced ht) hs

theorem solves_decision_from_count [Fintype A] (mode : QueryMode)
    (F : Table A → Prop) (k : Nat) (hs : Solves mode F countE k) :
    Solves mode F emptyE k := by
  cases mode with
  | adaptive => exact adaptive_decision_from_count F k hs
  | nonadaptive => exact nonadaptive_decision_from_count F k hs

noncomputable def worstCost (n L : Nat) (model : SideModel) (mode : QueryMode)
    (target : Table (Fin n) → B) : Nat :=
  Classical.choose (worstCost_exists n L model mode target).exists

theorem worstCost_spec (n L : Nat) (model : SideModel) (mode : QueryMode)
    (target : Table (Fin n) → B) :
    IsWorstCost (CostAtOrder n L model mode target) (worstCost n L model mode target) :=
  Classical.choose_spec (worstCost_exists n L model mode target).exists

/-- Compare worst costs using a simulation valid on every consistent
    reference fibre; no common maximizing fibre is assumed. -/
theorem worstCost_compare (n L : Nat) (m₁ m₂ : SideModel) (q₁ q₂ : QueryMode)
    (f : Table (Fin n) → B) (g' : Table (Fin n) → C)
    (hs : ∀ (T0 : Table (Fin n)) (K : Set (Fin n)) (r k : Nat),
      ProperIdeal T0 K → IsRank T0 r →
      Solves q₂ (ModelFibre m₂ K r L T0) g' k →
      Solves q₁ (ModelFibre m₁ K r L T0) f k) :
    worstCost n L m₁ q₁ f ≤ worstCost n L m₂ q₂ g' := by
  have hw₁ := worstCost_spec n L m₁ q₁ f
  have hw₂ := worstCost_spec n L m₂ q₂ g'
  rcases hw₁.2 with hz | hp
  · rw [hz]
    exact Nat.zero_le _
  · obtain ⟨T0, K, r, hi, hr, ho⟩ := hp
    obtain ⟨j, hj, _⟩ := model_optimum_exists q₂ m₂ K r L T0 g'
    have hle : worstCost n L m₁ q₁ f ≤ j :=
      optimalBudget_le_of_imp ho hj (fun k hk => hs T0 K r k hi hr hk)
    exact hle.trans (hw₂.1 j ⟨T0, K, r, hi, hr, hj⟩)

theorem worst_adaptive_le_nonadaptive (n L : Nat) (model : SideModel)
    (target : Table (Fin n) → B) :
    worstCost n L model .adaptive target ≤ worstCost n L model .nonadaptive target := by
  apply worstCost_compare
  intro T0 K r k _ _ hs
  exact nonadaptive_implies_adaptive T0 (ModelFibre model K r L T0) target k hs

theorem worst_strong_le_reduced (n L : Nat) (mode : QueryMode)
    (target : Table (Fin n) → B) :
    worstCost n L .strong mode target ≤ worstCost n L .reduced mode target := by
  apply worstCost_compare
  intro T0 K r k _ _ hs
  exact solves_strong_of_reduced mode K r L T0 target k hs

theorem worst_decision_le_count (n L : Nat) (model : SideModel) (mode : QueryMode) :
    worstCost n L model mode emptyE ≤ worstCost n L model mode countE := by
  apply worstCost_compare
  intro T0 K r k _ _ hs
  exact solves_decision_from_count mode (ModelFibre model K r L T0) k hs

theorem worstCost_le_square (n L : Nat) (model : SideModel) (mode : QueryMode)
    (target : Table (Fin n) → B) :
    worstCost n L model mode target ≤ n*n := by
  rcases (worstCost_spec n L model mode target).2 with hz | hp
  · rw [hz]
    exact Nat.zero_le _
  · exact costAtOrder_bound n L model mode target _ hp

/-- The endpoints of the eight quantities in Theorem 1. -/
theorem decision_cost_sandwich (n : Nat) (model : SideModel) (mode : QueryMode) :
    worstCost n 0 .strong .adaptive emptyE ≤ worstCost n 0 model mode emptyE ∧
    worstCost n 0 model mode emptyE ≤ worstCost n 0 .reduced .nonadaptive countE := by
  have hm₁ : worstCost n 0 .strong .adaptive emptyE ≤
      worstCost n 0 model .adaptive emptyE := by
    cases model with
    | reduced => exact worst_strong_le_reduced n 0 .adaptive emptyE
    | strong => exact Nat.le_refl _
  have hq₁ : worstCost n 0 model .adaptive emptyE ≤ worstCost n 0 model mode emptyE := by
    cases mode with
    | adaptive => exact Nat.le_refl _
    | nonadaptive => exact worst_adaptive_le_nonadaptive n 0 model emptyE
  have hm₂ : worstCost n 0 model mode countE ≤ worstCost n 0 .reduced mode countE := by
    cases model with
    | reduced => exact Nat.le_refl _
    | strong => exact worst_strong_le_reduced n 0 mode countE
  have hq₂ : worstCost n 0 .reduced mode countE ≤
      worstCost n 0 .reduced .nonadaptive countE := by
    cases mode with
    | adaptive => exact worst_adaptive_le_nonadaptive n 0 .reduced countE
    | nonadaptive => exact Nat.le_refl _
  exact ⟨hm₁.trans hq₁, (worst_decision_le_count n 0 model mode).trans (hm₂.trans hq₂)⟩

theorem count_cost_sandwich (n : Nat) (model : SideModel) (mode : QueryMode) :
    worstCost n 0 .strong .adaptive emptyE ≤ worstCost n 0 model mode countE ∧
    worstCost n 0 model mode countE ≤ worstCost n 0 .reduced .nonadaptive countE := by
  have hl := (decision_cost_sandwich n model mode).1.trans
    (worst_decision_le_count n 0 model mode)
  have hm : worstCost n 0 model mode countE ≤ worstCost n 0 .reduced mode countE := by
    cases model with
    | reduced => exact Nat.le_refl _
    | strong => exact worst_strong_le_reduced n 0 mode countE
  have hq : worstCost n 0 .reduced mode countE ≤
      worstCost n 0 .reduced .nonadaptive countE := by
    cases mode with
    | adaptive => exact worst_adaptive_le_nonadaptive n 0 .reduced countE
    | nonadaptive => exact Nat.le_refl _
  exact ⟨hl, hm.trans hq⟩

end P03
