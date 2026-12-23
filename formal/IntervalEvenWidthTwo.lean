import IntervalEvenSeries
import IntervalWidthOne

/-! The original even width-two numerator and its roots of unity. -/

namespace IntervalEvenWidthTwo

open IntervalMembership IntervalOriginal

private theorem conductor_eq {a : ℕ} (ha : 0 < a) : D (2 * a) 2 = a * (2 * a) := by
  unfold D
  congr 1
  unfold t
  omega

private theorem member_of_conductor_le {a n : ℕ} (ha : 0 < a) (hn : D (2 * a) 2 ≤ n) :
    Member (2 * a) 2 n := by
  have hm : 0 < 2 * a := by omega
  rw [conductor_eq ha] at hn
  rw [IntervalClassification.member_iff_mod_le hm]
  have hq := (Nat.le_div_iff_mul_le hm).mpr hn
  have hr := Nat.mod_lt n hm
  omega

open PowerSeries in
/-- The original polynomial is the numerator of the full even width-two membership series. -/
theorem numerator_eq {a : ℕ} (ha : 0 < a) :
    ((P (2 * a) 2 : Polynomial ℂ) : PowerSeries ℂ) = (1 - X) * memberSeries (2 * a) 2 :=
  IntervalWidthOne.numerator_of_tail (fun _ hn ↦ member_of_conductor_le ha hn)

open PowerSeries in
/-- The width-one geometric identity, expanded by two, gives a denominator-free series identity. -/
theorem series_cross_mul {a : ℕ} (ha : 0 < a) :
    (1 - X ^ (2 * a)) * (1 - X ^ (2 * (a + 1))) * memberSeries (2 * a) 2 =
      (1 + X ^ (2 * a + 1)) * (1 - X ^ (2 * (a * (a + 1)))) := by
  have h := congrArg (expand 2 (by decide) (R := ℂ)) (IntervalWidthOne.series_cross_mul ha)
  simp only [map_mul, map_sub, map_one, map_pow, expand_X, ← pow_mul] at h
  rw [memberSeries_eq]
  calc
    _ = (1 + X ^ (2 * a + 1)) *
        ((1 - X ^ (2 * a)) * (1 - X ^ (2 * (a + 1))) *
          expand 2 (by decide) (memberSeries a 1)) := by ring
    _ = _ := by rw [h]

open Polynomial in
/-- The denominator-free identity also holds for the original polynomial. -/
theorem polynomial_cross_mul {a : ℕ} (ha : 0 < a) :
    (1 - X ^ (2 * a)) * (1 - X ^ (2 * (a + 1))) * P (2 * a) 2 =
      (1 - X) * (1 + X ^ (2 * a + 1)) * (1 - X ^ (2 * (a * (a + 1)))) := by
  apply Polynomial.coe_injective ℂ
  push_cast
  rw [numerator_eq ha]
  calc
    _ = (1 - PowerSeries.X) *
        ((1 - PowerSeries.X ^ (2 * a)) * (1 - PowerSeries.X ^ (2 * (a + 1))) *
          memberSeries (2 * a) 2) := by ring
    _ = _ := by rw [series_cross_mul ha, mul_assoc]

/-- Each complex root of the original even width-two polynomial has finite order. -/
theorem root_of_unity {a : ℕ} (ha : 0 < a) {z : ℂ} (hz : (P (2 * a) 2).IsRoot z) :
    ∃ n : ℕ, 0 < n ∧ z ^ n = 1 := by
  have heq := congrArg (fun p : Polynomial ℂ ↦ p.eval z) (polynomial_cross_mul ha)
  have hprod : (1 - z) * (1 + z ^ (2 * a + 1)) * (1 - z ^ (2 * (a * (a + 1)))) = 0 := by
    simpa [Polynomial.IsRoot.def.mp hz] using heq.symm
  rcases mul_eq_zero.mp hprod with hleft | hlast
  · rcases mul_eq_zero.mp hleft with hfirst | hmiddle
    · exact ⟨1, Nat.one_pos, by simpa using (sub_eq_zero.mp hfirst).symm⟩
    · have hneg : z ^ (2 * a + 1) = -1 := by linear_combination hmiddle
      refine ⟨(2 * a + 1) * 2, by omega, ?_⟩
      rw [pow_mul, hneg]
      norm_num
  · have hp : 0 < 2 * (a * (a + 1)) := by positivity
    exact ⟨_, hp, (sub_eq_zero.mp hlast).symm⟩

end IntervalEvenWidthTwo
