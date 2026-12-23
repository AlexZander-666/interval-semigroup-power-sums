import IntervalClassification

/-! The full even width-two membership series splits by parity. -/

namespace IntervalEvenWidthTwo

open IntervalClassification IntervalOriginal PowerSeries

open scoped Classical in
/-- Expanding the width-one series by two and shifting its copy gives the width-two series. -/
theorem memberSeries_eq (a : ℕ) :
    memberSeries (2 * a) 2 =
      (1 + X ^ (2 * a + 1)) * expand 2 (by decide) (memberSeries a 1) := by
  refine PowerSeries.ext (fun n ↦ ?_)
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul', coeff_memberSeries]
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [coeff_expand_mul, coeff_memberSeries, member_even_width_two_at_even]
    by_cases hq : 2 * a + 1 ≤ 2 * q
    · have hn : ¬ 2 ∣ 2 * q - (2 * a + 1) := by omega
      rw [if_pos hq, coeff_expand_of_not_dvd _ _ _ hn, add_zero]
    · rw [if_neg hq, add_zero]
  · have hn : ¬ 2 ∣ 2 * q + 1 := by omega
    rw [coeff_expand_of_not_dvd _ _ _ hn, zero_add, member_even_width_two_at_odd]
    by_cases hq : a ≤ q
    · have hd : 2 * q + 1 - (2 * a + 1) = 2 * (q - a) := by omega
      simp [hd, hq]
    · simp [hq]

end IntervalEvenWidthTwo
