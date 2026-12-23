import IntervalMembership
import IntervalSparse
import IntervalRoots
import IntervalLog

/-! The reciprocal-root witness from the interval semigroup itself. -/

noncomputable section
namespace IntervalConclusion

open PowerSeries
open IntervalMembership (P)
open IntervalSparse (t k U)

/-- The reciprocal-root sum with all algebraic multiplicities. -/
theorem power_sum (m h : ℕ) (hh : 3 ≤ h) (hm : h < m) :
    ((P m h).roots.map (fun a ↦ a⁻¹ ^ k m h)).sum =
      1 + (-1 : ℂ) ^ t m h * k m h := by
  have h0 := IntervalMembership.coeff_P_zero (h := h) (by omega : 0 < m)
  have hk : 0 < k m h := Nat.succ_pos _
  have ht : 0 < t m h := Nat.succ_pos _
  rw [← IntervalRoots.ghost_eq_sum_roots _ h0 _ hk]
  let u : PowerSeries ℂ := U m h
  have hu : constantCoeff u = 0 := by
    simp [u, U, Polynomial.constantCoeff_coe, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
    omega
  have hs (j : ℕ) (hj : j ≤ k m h) :
      coeff (k m h) (u^j) = if j = t m h then (t m h : ℂ) else 0 := by
    simpa only [u, ← Polynomial.coe_pow, Polynomial.coeff_coe] using
      IntervalSparse.coeff_U_pow m h hh hm j hj
  have hd := IntervalMembership.geometric_dvd hh hm
  obtain ⟨q, hq⟩ := hd
  have hq' := congrArg (fun a : Polynomial ℂ ↦ (a : PowerSeries ℂ)) hq
  simp only [Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
    Polynomial.coe_one, Polynomial.coe_add] at hq'
  have htk : t m h ≤ k m h := by
    simp only [k, Nat.mul_add, Nat.mul_one]; omega
  have hT := IntervalSparse.k_lt m h hh hm
  rw [Nat.add_mul, one_mul] at hT
  have hid := IntervalLog.interval_identity (P m h) u m h (t m h) (k m h)
    (t m h * m + m) (by simpa only [Polynomial.constantCoeff_coe] using h0) hu
    (by omega) (by omega) ht htk hT (IntervalSparse.not_dvd_k m h hh hm)
    (IntervalSparse.add_not_dvd_k m h hh hm) hs ⟨_, hq'⟩
  simpa [IntervalRoots.ghost, IntervalGhost.ghost, IntervalGhost.euler, derivative_coe,
    mul_comm, mul_left_comm, mul_assoc] using hid


theorem norm_exceeds (m h : ℕ) (hh : 3 ≤ h) (hm : h < m) :
    ((P m h).natDegree : ℝ) < ‖((P m h).roots.map (fun a ↦ a⁻¹ ^ k m h)).sum‖ := by
  rw [power_sum m h hh hm, IntervalMembership.natDegree_P hh hm]
  have hl := IntervalSparse.tm_lt_k_sub_one m h
  have h' : (t m h * m : ℕ) + 1 < k m h := by omega
  have hr : ((t m h * m : ℕ) : ℝ) + 1 < k m h := by exact_mod_cast h'
  change ((t m h * m : ℕ) : ℝ) < _
  rcases neg_one_pow_eq_or ℂ (t m h) with hp | hn
  · rw [hp, one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    linarith
  · rw [hn, neg_one_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_neg,
      ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    linarith

end IntervalConclusion
