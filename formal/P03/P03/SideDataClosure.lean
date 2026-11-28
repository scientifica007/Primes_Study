import P03.MetadataBridge

set_option autoImplicit false
set_option warningAsError true

namespace P03
universe u
variable {A : Type u} [Fintype A]

/-- The actual quotient table on the common image carrier replaces the
    auxiliary masked-table presentation. The map itself depends only on K. -/
theorem reduced_quotient_payload_iff (K : Set A) (r : Nat) (T U : Table A)
    (ht : ProperIdeal T K) (hu : ProperIdeal U K) :
    SameReduced K r 0 T U ↔
    reesTable T K ht = reesTable U K hu ∧
    (∀ a b, a ∈ K ∨ b ∈ K → T.mul a b = U.mul a b) ∧
    (∀ x, leftIdeal T x = leftIdeal U x ∧ rightIdeal T x = rightIdeal U x) ∧
    IsRank T r ∧ IsRank U r ∧ g T r = g U r := by
  rw [reduced_level_zero_iff]
  constructor
  · rintro ⟨_, _, hq, hi, hlr, hr, hs, hg⟩
    exact ⟨(masked_iff_reesTable_eq T U K ht hu).mp hq, hi, hlr, hr, hs, hg⟩
  · rintro ⟨hq, hi, hlr, hr, hs, hg⟩
    exact ⟨ht, hu, (masked_iff_reesTable_eq T U K ht hu).mpr hq, hi, hlr, hr, hs, hg⟩

/-- Strong payload without redundant r and g_r on the candidate.
    The reference rank is used solely to select the reference fibre. -/
def StrongPayload (K : Set A) (T U : Table A) : Prop :=
  (∀ a b, mask K (T.mul a b) = mask K (U.mul a b)) ∧
  (∀ a b, a ∈ K ∨ b ∈ K → T.mul a b = U.mul a b) ∧
  (∀ x, leftIdeal T x = leftIdeal U x ∧ rightIdeal T x = rightIdeal U x) ∧
  (∀ j, h T j = h U j) ∧
  (∀ x, twoSidedIdeal T x = twoSidedIdeal U x) ∧
  (∀ x, UnitLabel T x ↔ UnitLabel U x) ∧
  (∀ a b, UnitLabel T a ∨ UnitLabel T b → T.mul a b = U.mul a b) ∧
  (∀ x, Regular T x ↔ Regular U x) ∧
  (∀ x, Idempotent T x ↔ Idempotent U x) ∧
  (∀ x, twoSidedIdeal T x ≠ Set.univ →
    ∀ a b, a ∈ twoSidedIdeal T x → b ∈ twoSidedIdeal T x →
      T.mul a b = U.mul a b)

theorem strong_payload_iff (K : Set A) (r : Nat) (T U : Table A)
    (ht : ProperIdeal T K) (hu : ProperIdeal U K) (hr : IsRank T r) :
    SameStrong K r 0 T U ↔ StrongPayload K T U := by
  constructor
  · rintro ⟨hred, hh, hj, hunit, ha, hreg, hid, hp⟩
    obtain ⟨_, _, hq, hi, hlr, _, _, _⟩ :=
      (reduced_level_zero_iff K r T U).mp hred
    exact ⟨hq, hi, hlr, hh, hj, hunit, ha, hreg, hid, hp⟩
  · rintro ⟨hq, hi, hlr, hh, hj, hunit, ha, hreg, hid, hp⟩
    obtain ⟨s, hs⟩ := exists_rank U
    obtain ⟨he, hg⟩ := same_h_rank_and_count T U r s hr hs hh
    subst s
    have hred := (reduced_level_zero_iff K r T U).mpr
      ⟨ht, hu, hq, hi, hlr, hr, hs, hg⟩
    exact ⟨hred, hh, hj, hunit, ha, hreg, hid, hp⟩

/-- No coefficients beyond the carrier size can occur in H. -/
theorem h_above_card_zero (T : Table A) (j : Nat) (hj : Fintype.card A < j) :
    h T j = 0 := by
  classical
  unfold h
  apply Finset.card_eq_zero.mpr
  ext S
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.not_mem_empty, iff_false]
  intro hm
  have hle := Finset.card_le_card hm.1.1
  rw [Finset.card_univ, hm.1.2] at hle
  omega

theorem h_coefficients_iff (T U : Table A) :
    (∀ j, h T j = h U j) ↔ (∀ j ≤ Fintype.card A, h T j = h U j) := by
  constructor
  · exact fun hh j _ => hh j
  · intro hh j
    by_cases hj : j ≤ Fintype.card A
    · exact hh j hj
    · rw [h_above_card_zero T j (Nat.lt_of_not_ge hj),
          h_above_card_zero U j (Nat.lt_of_not_ge hj)]

end P03
