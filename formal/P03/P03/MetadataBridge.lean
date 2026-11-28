import P03.ReesBridge

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u
variable {A : Type u} [Fintype A]

theorem generating_card_pos (T : Table A) (S : Finset A)
    (hs : Generates T (↑S : Set A)) : 0 < g T S.card := by
  classical
  unfold g
  apply Finset.card_pos.mpr
  refine ⟨S, ?_⟩
  simp only [generatorSetsOfSize, Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨⟨Finset.subset_univ S, True.intro⟩, hs⟩

theorem rank_le_generating_card (T : Table A) (r : Nat) (hr : IsRank T r)
    (S : Finset A) (hs : Generates T (↑S : Set A)) : r ≤ S.card := by
  by_contra hn
  have hz := hr.2 S.card (Nat.lt_of_not_ge hn)
  have hp := generating_card_pos T S hs
  omega

theorem rank_generators_minimal (T : Table A) (r : Nat) (hr : IsRank T r)
    (S : Finset A) (hc : S.card = r) (hs : Generates T (↑S : Set A)) :
    InclusionMinimal T S := by
  refine ⟨hs, ?_⟩
  intro R hR hgen
  have hl := Finset.card_lt_card hR
  have hle := rank_le_generating_card T r hr R hgen
  omega

theorem h_rank_eq_g (T : Table A) (r : Nat) (hr : IsRank T r) :
    h T r = g T r := by
  classical
  unfold h g generatorSetsOfSize
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  constructor
  · rintro ⟨hm, hmin⟩
    exact ⟨hm, hmin.1⟩
  · rintro ⟨hm, hgen⟩
    exact ⟨hm, rank_generators_minimal T r hr S hm.2 hgen⟩

theorem h_below_rank_zero (T : Table A) (r j : Nat) (hr : IsRank T r)
    (hj : j < r) : h T j = 0 := by
  classical
  unfold h
  apply Finset.card_eq_zero.mpr
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.not_mem_empty, iff_false]
  intro hm
  have hl := rank_le_generating_card T r hr S hm.2.1
  omega

theorem rank_from_h (T : Table A) (r : Nat) (hr : IsRank T r) :
    0 < h T r ∧ ∀ j < r, h T j = 0 := by
  exact ⟨by rw [h_rank_eq_g T r hr]; exact hr.1, fun j hj => h_below_rank_zero T r j hr hj⟩

theorem same_h_rank_and_count (T U : Table A) (r s : Nat)
    (ht : IsRank T r) (hu : IsRank U s) (hh : ∀ j, h T j = h U j) :
    r = s ∧ g T r = g U s := by
  have ht' := rank_from_h T r ht
  have hu' := rank_from_h U s hu
  have he : r = s := by
    rcases lt_trichotomy r s with hl | he | hl
    · have hz := hu'.2 r hl
      have hp := ht'.1
      rw [hh r, hz] at hp
      omega
    · exact he
    · have hz := ht'.2 s hl
      have hp := hu'.1
      rw [hh s] at hz
      omega
  subst s
  exact ⟨rfl, (h_rank_eq_g T r ht).symm.trans ((hh r).trans (h_rank_eq_g U r hu))⟩

/-- At level zero the coefficient family in SameReduced is exactly g_r. -/
theorem reduced_level_zero_iff (K : Set A) (r : Nat) (T U : Table A) :
    SameReduced K r 0 T U ↔
    ProperIdeal T K ∧ ProperIdeal U K ∧
    (∀ a b, mask K (T.mul a b) = mask K (U.mul a b)) ∧
    (∀ a b, a ∈ K ∨ b ∈ K → T.mul a b = U.mul a b) ∧
    (∀ x, leftIdeal T x = leftIdeal U x ∧ rightIdeal T x = rightIdeal U x) ∧
    IsRank T r ∧ IsRank U r ∧ g T r = g U r := by
  constructor
  · rintro ⟨ht, hu, hq, hi, hLR, hr, hs, hg⟩
    exact ⟨ht, hu, hq, hi, hLR, hr, hs, by simpa using hg 0 (Nat.le_refl 0)⟩
  · rintro ⟨ht, hu, hq, hi, hLR, hr, hs, hg⟩
    refine ⟨ht, hu, hq, hi, hLR, hr, hs, ?_⟩
    intro j hj
    have he : j = 0 := Nat.eq_zero_of_le_zero hj
    subst j
    simpa using hg

end P03
