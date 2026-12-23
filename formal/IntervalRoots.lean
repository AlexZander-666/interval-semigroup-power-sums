import Mathlib

/-! The coefficients of the negative logarithmic derivative of a polynomial
are power sums of its reciprocal roots. -/

noncomputable section

namespace IntervalRoots

/-- The coefficient of the formal negative logarithmic derivative multiplied by the variable. -/
def ghost (P : Polynomial ℂ) (k : ℕ) : ℂ :=
  PowerSeries.coeff k (-(PowerSeries.X : PowerSeries ℂ) *
    (↑(Polynomial.derivative P) : PowerSeries ℂ) * (↑P : PowerSeries ℂ)⁻¹)

open PowerSeries

private theorem ghost_mul (P Q : Polynomial ℂ) (hP : P.coeff 0 ≠ 0)
    (hQ : Q.coeff 0 ≠ 0) (k : ℕ) : ghost (P * Q) k = ghost P k + ghost Q k := by
  simp only [ghost, Polynomial.derivative_mul, Polynomial.coe_add, Polynomial.coe_mul,
    PowerSeries.mul_inv_rev, ← map_add]
  congr 1
  calc
    _ = (-X * ↑(Polynomial.derivative P) * (↑P)⁻¹) * ((↑Q : PowerSeries ℂ) * (↑Q)⁻¹) +
        (-X * ↑(Polynomial.derivative Q) * (↑Q)⁻¹) * ((↑P : PowerSeries ℂ) * (↑P)⁻¹) := by ring
    _ = _ := by
      simp only [PowerSeries.mul_inv_cancel _ (Polynomial.constantCoeff_coe Q ▸ hQ),
        PowerSeries.mul_inv_cancel _ (Polynomial.constantCoeff_coe P ▸ hP), mul_one]

private theorem ghost_X_sub_C (a : ℂ) (ha : a ≠ 0) (n : ℕ) :
    ghost (Polynomial.X - Polynomial.C a) (n + 1) = a⁻¹ ^ (n + 1) := by
  simp only [ghost, Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C,
    sub_zero, Polynomial.coe_one, mul_one, Polynomial.coe_sub, Polynomial.coe_X, Polynomial.coe_C]
  have h0 : constantCoeff (X - C a : PowerSeries ℂ) ≠ 0 := by simpa using ha
  have hinv : (X - C a : PowerSeries ℂ)⁻¹ = -invUnitsSub (Units.mk0 a ha) := by
    apply (inv_eq_iff_mul_eq_one h0).2
    rw [← neg_sub (C a) X, neg_mul_neg]
    exact invUnitsSub_mul_sub (Units.mk0 a ha)
  simp only [hinv, neg_mul_neg, coeff_succ_X_mul, coeff_invUnitsSub, one_divp,
    Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0, inv_pow]

private theorem ghost_prod_X_sub_C (s : Multiset ℂ)
    (h : (s.map (Polynomial.X - Polynomial.C ·)).prod.coeff 0 ≠ 0) (n : ℕ) :
    ghost (s.map (Polynomial.X - Polynomial.C ·)).prod (n + 1) =
      (s.map (fun a ↦ a⁻¹ ^ (n + 1))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [ghost]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_coeff_zero,
      Multiset.sum_cons] at h ⊢
    have ha : (Polynomial.X - Polynomial.C a).coeff 0 ≠ 0 := left_ne_zero_of_mul h
    rw [ghost_mul _ _ ha (right_ne_zero_of_mul h), ghost_X_sub_C a (by simpa using ha),
      ih (right_ne_zero_of_mul h)]

/-- Each positive-degree ghost coefficient is a power sum over the roots with multiplicities. -/
theorem ghost_eq_sum_roots (P : Polynomial ℂ) (hP : P.coeff 0 = 1) (k : ℕ) (hk : 0 < k) :
    ghost P k = (P.roots.map (fun a ↦ a⁻¹ ^ k)).sum := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have h0 : P.coeff 0 ≠ 0 := by simp [hP]
  have hfactor := (IsAlgClosed.splits P).eq_prod_roots
  rw [hfactor, Polynomial.mul_coeff_zero] at h0
  conv_lhs => rw [hfactor]
  rw [ghost_mul _ _ (left_ne_zero_of_mul h0) (right_ne_zero_of_mul h0),
    ghost_prod_X_sub_C _ (right_ne_zero_of_mul h0) n]
  simp [ghost]

/-- If all roots lie on the unit circle, a positive-degree ghost coefficient has norm at most
the degree. -/
theorem norm_ghost_le_natDegree (P : Polynomial ℂ) (hP : P.coeff 0 = 1) (k : ℕ) (hk : 0 < k)
    (hroots : ∀ a ∈ P.roots, ‖a‖ = 1) : ‖ghost P k‖ ≤ (P.natDegree : ℝ) := by
  rw [ghost_eq_sum_roots P hP k hk]
  refine (norm_multiset_sum_le _).trans ?_
  rw [Multiset.map_map]
  calc
    _ = (P.roots.map (fun _ ↦ (1 : ℝ))).sum := by
      exact congrArg Multiset.sum (Multiset.map_congr rfl
        (fun a ha ↦ by simp [norm_pow, norm_inv, hroots a ha]))
    _ ≤ (P.natDegree : ℝ) := by
      simpa using (Nat.cast_le.mpr (Polynomial.card_roots' P) :
        (P.roots.card : ℝ) ≤ (P.natDegree : ℝ))

end IntervalRoots
