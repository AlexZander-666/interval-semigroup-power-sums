import Mathlib

/-! Low-order invariance of the formal logarithmic derivative. -/

noncomputable section

namespace IntervalGhost

open PowerSeries

abbrev Series := PowerSeries ℂ

/-- Euler derivative of a complex formal series. -/
def euler (f : Series) : Series := (derivative ℂ f) * X

/-- Negative logarithmic derivative multiplied by the variable. -/
def ghost (f : Series) : Series := -(euler f) * f⁻¹

theorem coeff_euler (f : Series) (k : ℕ) : coeff k (euler f) = (k : ℂ) * coeff k f := by
  cases k <;> simp [euler, coeff_derivative, mul_comm]


theorem euler_preserves {f : Series} {T : ℕ} (h : X ^ T ∣ f) : X ^ T ∣ euler f := by
  simpa only [X_pow_dvd_iff, coeff_euler] using
    (fun i (hi : i < T) ↦ mul_eq_zero_of_right (i : ℂ) ((X_pow_dvd_iff.mp h) i hi) :
      ∀ i < T, (i : ℂ) * coeff i f = 0)


theorem ghost_mul_self (f : Series) (hf : constantCoeff f ≠ 0) : ghost f * f = - euler f := by
  simp [ghost, mul_assoc, PowerSeries.inv_mul_cancel f hf]


theorem euler_mul (f g : Series) : euler (f * g) = euler f * g + f * euler g := by
  simp only [euler, Derivation.leibniz, smul_eq_mul]; ring

theorem ghost_mul (f g : Series) (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0) :
    ghost (f*g) = ghost f + ghost g := by
  apply mul_right_cancel₀ (show f * g ≠ 0 from fun h ↦ (mul_ne_zero hf hg)
    (by simpa using congrArg (constantCoeff (R := ℂ)) h))
  rw [ghost_mul_self _ (by simpa using mul_ne_zero hf hg), euler_mul]
  linear_combination -g * (ghost_mul_self f hf) - f * (ghost_mul_self g hg)


theorem ghost_congr {f g : Series} {T : ℕ} (hf : constantCoeff f ≠ 0)
    (hg : constantCoeff g ≠ 0) (h : X ^ T ∣ f-g) : X ^ T ∣ ghost f - ghost g := by
  have h₁ : X ^ T ∣ -euler (f-g) - ghost g * (f-g) :=
    dvd_sub (dvd_neg.mpr (euler_preserves h)) (dvd_mul_of_dvd_right h _)
  have h₂ : -euler (f-g) - ghost g * (f-g) = (ghost f - ghost g) * f := by
    have hs : euler (f-g) = euler f - euler g := by simp [euler, sub_mul]
    rw [hs]
    linear_combination - (ghost_mul_self f hf) + (ghost_mul_self g hg)
  rw [h₂] at h₁
  simpa [mul_assoc, PowerSeries.mul_inv_cancel f hf] using
    dvd_mul_of_dvd_left h₁ f⁻¹

end IntervalGhost
