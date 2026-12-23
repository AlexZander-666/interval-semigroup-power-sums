import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Complex.Basic

/-! The selected coefficient of the sparse polynomial for the interval generators. -/

open scoped BigOperators
open Polynomial

namespace IntervalSparse

/-- The interior generators, with coefficient one. -/
noncomputable def U (m h : ℕ) : ℂ[X] :=
  ∑ i ∈ Finset.range (h - 1), X ^ (m + 1 + i)

/-- The first interval length after which successive intervals meet or are adjacent. -/
def t (m h : ℕ) : ℕ := (m - 2) / h + 1

/-- The index of the selected coefficient. -/
def k (m h : ℕ) : ℕ := t m h * (m + 1) + 1

private theorem coeff_one_pow (v : ℂ[X]) (h0 : constantCoeff v = 1)
    (h1 : v.coeff 1 = 1) (j : ℕ) : (v ^ j).coeff 1 = (j : ℂ) := by
  induction j with
  | zero => simp [coeff_one]
  | succ j ih =>
    simp only [← constantCoeff_apply, map_pow, h0, one_pow, pow_succ', mul_coeff_one, h1, ih,
      one_mul, Nat.cast_succ]

private theorem coeff_offset (h n : ℕ) (hn : n < h - 1) :
    (∑ i ∈ Finset.range (h - 1), (X : ℂ[X]) ^ i).coeff n = 1 := by
  simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq, if_pos (Finset.mem_range.mpr hn)]

private theorem U_pow_factor (m h j : ℕ) :
    U m h ^ j = (X : ℂ[X]) ^ (j * (m + 1)) *
      (∑ i ∈ Finset.range (h - 1), (X : ℂ[X]) ^ i) ^ j := by
  rw [Nat.mul_comm j, pow_mul, ← mul_pow, Finset.mul_sum]
  simp only [U, pow_add]

private theorem coeff_U_pow_at_next (m h j : ℕ) (hh : 3 ≤ h) :
    (U m h ^ j).coeff (j * (m + 1) + 1) = (j : ℂ) := by
  simpa only [U_pow_factor, add_comm (j * (m + 1)) 1, coeff_X_pow_mul] using
    coeff_one_pow (∑ i ∈ Finset.range (h - 1), X ^ i)
      (coeff_offset h 0 (by omega)) (coeff_offset h 1 (by omega)) j

private theorem before_t_mul_lt_k (m h j : ℕ) (hj : j < t m h) :
    j * (m + h) < k m h := by
  have hj' : j ≤ (m - 2) / h := Nat.le_of_lt_succ hj
  have hmul := (Nat.mul_le_mul_right h hj').trans (Nat.div_mul_le_self (m - 2) h)
  have hnext := Nat.mul_le_mul_right m (Nat.succ_le_of_lt hj)
  simp only [k, Nat.mul_add, Nat.succ_mul, Nat.mul_one] at hnext ⊢
  omega

private theorem natDegree_U_le (m h : ℕ) : (U m h).natDegree ≤ m + h := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [natDegree_X_pow]
  have hi' := Finset.mem_range.mp hi
  omega

/-- At the selected index, only the selected power contributes, with coefficient `t m h`. -/
theorem coeff_U_pow (m h : ℕ) (hh : 3 ≤ h) (hm : h < m)
    (j : ℕ) (hj : j ≤ k m h) :
    ((U m h) ^ j).coeff (k m h) = if j = t m h then (t m h : ℂ) else 0 := by
  rcases lt_trichotomy j (t m h) with hlt | rfl | hgt
  · rw [if_neg hlt.ne]
    exact coeff_eq_zero_of_natDegree_lt
      ((natDegree_pow_le_of_le j (natDegree_U_le m h)).trans_lt (before_t_mul_lt_k m h j hlt))
  · simpa [k] using coeff_U_pow_at_next m h (t m h) hh
  · rw [if_neg hgt.ne', U_pow_factor, coeff_X_pow_mul']
    have hnext := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt hgt)
    simp only [Nat.succ_mul] at hnext
    exact if_neg (by unfold k; omega)

/-- The selected coefficient lies below the truncation index. -/
theorem k_lt (m h : ℕ) (hh : 3 ≤ h) (hm : h < m) :
    k m h < (t m h + 1) * m := by
  have hdiv : (m - 2) / h < m - 2 := Nat.div_lt_self (by omega) (by omega)
  simp only [k, t, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
  omega

/-- The degree bound is strictly smaller than one less than the selected index. -/
theorem tm_lt_k_sub_one (m h : ℕ) : t m h * m < k m h - 1 := by
  simp only [k, Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one, t]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

private theorem not_dvd_between (a q n : ℕ) (hlo : q * a < n) (hhi : n < (q + 1) * a) :
    ¬ a ∣ n := by
  rintro ⟨b, rfl⟩
  rw [Nat.mul_comm a b] at hlo hhi
  exact Nat.not_lt_of_ge (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_right hlo))
    (Nat.lt_of_mul_lt_mul_right hhi)

/-- The selected index is not a multiple of the least generator. -/
theorem not_dvd_k (m h : ℕ) (hh : 3 ≤ h) (hm : h < m) :
    ¬ m ∣ k m h := by
  refine not_dvd_between m (t m h) (k m h) ?_ (k_lt m h hh hm)
  have hlo := tm_lt_k_sub_one m h
  omega

/-- The selected index is not a multiple of the greatest generator. -/
theorem add_not_dvd_k (m h : ℕ) (hh : 3 ≤ h) (_hm : h < m) :
    ¬ (m + h) ∣ k m h := by
  refine not_dvd_between (m + h) ((m - 2) / h) (k m h)
    (before_t_mul_lt_k m h _ (Nat.lt_succ_self _)) ?_
  change k m h < t m h * (m + h)
  have hmul := Nat.mul_le_mul_left (t m h) hh
  have ht : 0 < t m h := Nat.succ_pos _
  simp only [k, Nat.mul_add, Nat.mul_one]
  omega

end IntervalSparse
