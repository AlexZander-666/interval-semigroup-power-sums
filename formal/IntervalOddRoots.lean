import UnitRoots
import IntervalClassification

namespace IntervalClassification

open IntervalMembership

/-- The polynomial for three consecutive generators of odd multiplicity,
identified by its full membership series, has a zero off the unit circle. -/
theorem odd_width_two_off_circle (a : ℕ) (ha : 0 < a) :
    ∃ p : Polynomial ℂ,
      (p : PowerSeries ℂ) = (1 - PowerSeries.X) * IntervalOriginal.memberSeries (2*a+1) 2 ∧
      ∃ z, p.IsRoot z ∧ ‖z‖ ≠ 1 := by
  refine ⟨P (2*a+1) 2, odd_width_two_numerator ha, ?_⟩
  apply IntervalUnitRoots.exists_off_circle
  · exact odd_width_two_monic ha
  · exact coeff_P_zero (by omega)
  · exact odd_width_two_coeff_one ha
  · exact odd_width_two_nextCoeff ha

end IntervalClassification
