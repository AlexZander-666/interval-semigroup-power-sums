import IntervalRoots

/-! A monic polynomial with constant term one and all roots of norm one
has conjugate first and next-to-leading coefficients. -/

namespace IntervalUnitRoots

open Polynomial ComplexConjugate

theorem first_ghost (p : Polynomial ℂ) (h₀ : p.coeff 0 = 1) :
    IntervalRoots.ghost p 1 = -p.coeff 1 := by
  rw [IntervalRoots.ghost, neg_mul, neg_mul, mul_assoc, map_neg]
  congr 1
  rw [show 1 = 0 + 1 by decide, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
  simp [Polynomial.constantCoeff_coe, Polynomial.coeff_derivative, h₀]

theorem coefficient_constraint (p : Polynomial ℂ) (hm : p.Monic) (h₀ : p.coeff 0 = 1)
    (hcircle : ∀ a ∈ p.roots, ‖a‖ = 1) : p.coeff 1 = conj p.nextCoeff := by
  have hsum := IntervalRoots.ghost_eq_sum_roots p h₀ 1 (by decide)
  rw [first_ghost p h₀] at hsum
  have hinv : p.roots.map (fun a : ℂ ↦ a⁻¹ ^ 1) = p.roots.map conj := by
    apply Multiset.map_congr rfl
    intro a ha
    have hs : Complex.normSq a = 1 := by rw [Complex.normSq_eq_norm_sq, hcircle a ha]; norm_num
    simp [Complex.inv_def, hs]
  rw [hinv, ← map_multiset_sum] at hsum
  rw [(IsAlgClosed.splits p).nextCoeff_eq_neg_sum_roots_of_monic hm, map_neg]
  linear_combination -hsum

theorem exists_off_circle (p : Polynomial ℂ) (hm : p.Monic) (h₀ : p.coeff 0 = 1)
    (h₁ : p.coeff 1 = -1) (hnext : p.nextCoeff = 0) :
    ∃ a, p.IsRoot a ∧ ‖a‖ ≠ 1 := by
  by_contra! h
  have hcircle : ∀ a ∈ p.roots, ‖a‖ = 1 := fun a ha ↦ h a (mem_roots hm.ne_zero |>.mp ha)
  have heq := coefficient_constraint p hm h₀ hcircle
  rw [h₁, hnext, map_zero] at heq
  norm_num at heq

end IntervalUnitRoots
