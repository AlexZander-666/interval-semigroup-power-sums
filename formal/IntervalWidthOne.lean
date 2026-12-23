import IntervalOriginal

/-! The actual membership series and polynomial for two consecutive generators. -/

namespace IntervalWidthOne

open IntervalMembership IntervalOriginal
open scoped BigOperators Classical

/-- The two generator counts in the standard form, with the second count reduced modulo m. -/
def NormalForm (m n : ℕ) (uv : ℕ × ℕ) : Prop :=
  uv.2 < m ∧ n = uv.1 * m + uv.2 * (m + 1)

private theorem normalForm_coordinates {m n : ℕ} (hm : 0 < m) {uv : ℕ × ℕ}
    (h : NormalForm m n uv) :
    n % m = uv.2 ∧ n / m = uv.1 + uv.2 := by
  obtain ⟨hsmall, hsum⟩ := h
  rw [hsum, show uv.1 * m + uv.2 * (m + 1) = uv.2 + (uv.1 + uv.2) * m by ring]
  simp [Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hsmall, Nat.mod_eq_of_lt hsmall]

private theorem normalForm_member {m n : ℕ} {uv : ℕ × ℕ} (h : NormalForm m n uv) :
    Member m 1 n := by
  apply member_iff_exists_length.mpr
  refine ⟨uv.1 + uv.2, lengthMember_iff.mpr ?_⟩
  rw [h.2]
  constructor <;> grind [Nat.add_mul, Nat.mul_add]

private theorem normalForm_of_rem_le_div {m n : ℕ} (hm : 0 < m)
    (hrem : n % m ≤ n / m) : NormalForm m n (n / m - n % m, n % m) := by
  have hdecomp := Nat.mod_add_div' n m
  refine ⟨Nat.mod_lt n hm, ?_⟩
  rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.add_mul,
    Nat.sub_add_cancel hrem]
  omega

private theorem member_iff_rem_le_div {m n : ℕ} (hm : 0 < m) :
    Member m 1 n ↔ n % m ≤ n / m := by
  refine ⟨?_, fun h ↦ normalForm_member (normalForm_of_rem_le_div hm h)⟩
  intro h
  obtain ⟨j, hj⟩ := member_iff_exists_length.mp h
  obtain ⟨hleft, hright⟩ := lengthMember_iff.mp hj
  have hq := (Nat.le_div_iff_mul_le hm).mpr hleft
  have hub := hright.trans (Nat.mul_le_mul_right (m + 1) hq)
  rw [Nat.mul_add, Nat.mul_one] at hub
  have hdecomp := Nat.mod_add_div' n m
  omega

/-- Membership in the original interval has a unique standard form. -/
theorem member_iff_existsUnique_normalForm {m n : ℕ} (hm : 0 < m) :
    Member m 1 n ↔ ∃! uv, NormalForm m n uv := by
  constructor
  · intro hn
    refine ⟨(n / m - n % m, n % m), normalForm_of_rem_le_div hm ((member_iff_rem_le_div hm).mp hn), ?_⟩
    intro uv huv
    obtain ⟨hr, hq⟩ := normalForm_coordinates hm huv
    exact Prod.ext (by simp [hr, hq]) hr.symm
  · rintro ⟨uv, huv, _⟩
    exact normalForm_member huv

open PowerSeries in
private theorem coeff_monomial_sum (m n : ℕ) (hm : 0 < m) :
    coeff n (∑ v ∈ Finset.range m, (X : PowerSeries ℂ) ^ (v * (m + 1))) =
      if n = (n % m) * (m + 1) then 1 else 0 := by
  simp only [map_sum]
  rw [Finset.sum_eq_single (n % m)]
  · rw [coeff_X_pow]
  · intro v hv hne
    rw [coeff_X_pow]
    apply if_neg
    intro heq
    have hform : NormalForm m n (0, v) := ⟨Finset.mem_range.mp hv, by simpa using heq⟩
    exact hne (normalForm_coordinates hm hform).1.symm
  · intro hv
    exact (hv (Finset.mem_range.mpr (Nat.mod_lt n hm))).elim

private theorem at_residue_multiple {m n : ℕ} (hm : 0 < m) :
    n = (n % m) * (m + 1) ↔ n % m = n / m := by
  constructor
  · intro hn
    have hf : NormalForm m n (0, n % m) := ⟨Nat.mod_lt n hm, by simpa using hn⟩
    simpa using (normalForm_coordinates hm hf).2.symm
  · intro hn
    nth_rw 1 [← Nat.mod_add_div' n m]
    rw [← hn]
    ring

open PowerSeries in
private theorem coeff_shift_members {m n : ℕ} (hm : 0 < m) :
    coeff n (X ^ m * memberSeries m 1) = if n % m < n / m then 1 else 0 := by
  rw [coeff_X_pow_mul']
  by_cases hn : m ≤ n
  · have hsum : n - m + 1 * m = n := by omega
    have hr : n % m = (n - m) % m := by
      calc
        n % m = (n - m + 1 * m) % m := congrArg (· % m) hsum.symm
        _ = (n - m) % m := Nat.add_mul_mod_self_right _ _ _
    have hq : n / m = (n - m) / m + 1 := by
      calc
        n / m = (n - m + 1 * m) / m := congrArg (· / m) hsum.symm
        _ = (n - m) / m + 1 := Nat.add_mul_div_right _ _ hm
    have hquot : n % m < n / m ↔ (n - m) % m ≤ (n - m) / m := by
      rw [hr, hq]
      omega
    simp [hn, hquot, member_iff_rem_le_div hm]
  · simp [hn, Nat.div_eq_of_lt (Nat.lt_of_not_ge hn)]

open PowerSeries in
/-- Removing the shift by m leaves exactly the bounded multiples of m + 1. -/
theorem series_sub_shift {m : ℕ} (hm : 0 < m) :
    (1 - X ^ m) * memberSeries m 1 =
      ∑ v ∈ Finset.range m, (X : PowerSeries ℂ) ^ (v * (m + 1)) := by
  refine PowerSeries.ext (fun n ↦ ?_)
  rw [sub_mul, one_mul, map_sub, coeff_memberSeries, coeff_shift_members hm,
    coeff_monomial_sum m n hm, member_iff_rem_le_div hm]
  simp only [at_residue_multiple hm]
  rcases lt_trichotomy (n % m) (n / m) with hlt | heq | hgt
  · simp [hlt, hlt.le, hlt.ne]
  · simp [heq]
  · simp [hgt.not_ge, hgt.not_gt, hgt.ne']

open PowerSeries in
/-- The two-generator geometric identity for the actual full membership series. -/
theorem series_cross_mul {m : ℕ} (hm : 0 < m) :
    (1 - X ^ m) * (1 - X ^ (m + 1)) * memberSeries m 1 = 1 - X ^ (m * (m + 1)) := by
  calc
    _ = (∑ v ∈ Finset.range m, ((X : PowerSeries ℂ) ^ (m + 1)) ^ v) *
          (1 - X ^ (m + 1)) := by
      rw [mul_right_comm, series_sub_shift hm]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      rw [← pow_mul, Nat.mul_comm]
    _ = _ := by rw [geom_sum_mul_neg, ← pow_mul, Nat.mul_comm]

open PowerSeries in
private theorem one_sub_X_mul_allOnes : (1 - X) * mk (fun _ ↦ 1 : ℕ → ℂ) = 1 := by
  refine PowerSeries.ext (fun n ↦ ?_)
  cases n with
  | zero => simp [sub_mul]
  | succ n => simp [sub_mul]

open PowerSeries in
/-- Whenever all degrees from D onwards are members, the original polynomial
is the numerator of the actual full membership series. -/
theorem numerator_of_tail {m h : ℕ} (htail : ∀ n, D m h ≤ n → Member m h n) :
    ((P m h : Polynomial ℂ) : PowerSeries ℂ) = (1 - X) * memberSeries m h := by
  have hseries : memberSeries m h =
      (membershipSeries m h (D m h) : PowerSeries ℂ) +
        X ^ D m h * mk (fun _ ↦ 1 : ℕ → ℂ) := by
    refine PowerSeries.ext (fun n ↦ ?_)
    rw [map_add, Polynomial.coeff_coe, coeff_membershipSeries, coeff_X_pow_mul', coeff_memberSeries,
      coeff_mk]
    by_cases hn : n < D m h
    · simp [hn, hn.not_ge]
    · have hle := le_of_not_gt hn
      simp [hn, hle, htail n hle]
  rw [hseries, mul_add, mul_left_comm (1 - X), one_sub_X_mul_allOnes, mul_one]
  simp [P]

private theorem widthOne_tail {m n : ℕ} (hm : 0 < m) (hn : D m 1 ≤ n) :
    Member m 1 n := by
  rw [member_iff_rem_le_div hm]
  have hq := (Nat.le_div_iff_mul_le hm).mpr hn
  have hr := Nat.mod_lt n hm
  unfold t at hq
  simp only [Nat.div_one] at hq
  omega

open PowerSeries in
/-- The original width-one polynomial is the numerator of its membership series. -/
theorem numerator_eq {m : ℕ} (hm : 0 < m) :
    ((P m 1 : Polynomial ℂ) : PowerSeries ℂ) = (1 - X) * memberSeries m 1 :=
  numerator_of_tail (fun _ hn ↦ widthOne_tail hm hn)

open Polynomial in
/-- Clearing the denominator gives a polynomial identity on the original numerator. -/
theorem polynomial_cross_mul {m : ℕ} (hm : 0 < m) :
    (1 - X ^ m) * (1 - X ^ (m + 1)) * P m 1 = (1 - X) * (1 - X ^ (m * (m + 1))) := by
  apply Polynomial.coe_injective ℂ
  push_cast
  rw [numerator_eq hm]
  calc
    _ = (1 - PowerSeries.X) *
        ((1 - PowerSeries.X ^ m) * (1 - PowerSeries.X ^ (m + 1)) * memberSeries m 1) := by ring
    _ = _ := by rw [series_cross_mul hm]

/-- Every complex root of the original width-one polynomial satisfies the displayed root-of-unity equation. -/
theorem root_pow_eq_one {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : (P m 1).IsRoot z) :
    z ^ (m * (m + 1)) = 1 := by
  have heq := congrArg (fun p : Polynomial ℂ ↦ p.eval z) (polynomial_cross_mul hm)
  simp [Polynomial.IsRoot.def.mp hz] at heq
  rcases heq with h | h
  · simp [show z = 1 from (sub_eq_zero.mp h).symm]
  · exact (sub_eq_zero.mp h).symm

/-- Every complex root of the original width-one polynomial is a root of unity. -/
theorem root_isOfFinOrder {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : (P m 1).IsRoot z) :
    IsOfFinOrder z :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨m * (m + 1), Nat.mul_pos hm (Nat.succ_pos m), root_pow_eq_one hm hz⟩

/-- The least generator one gives the constant polynomial. -/
theorem P_one : P 1 1 = 1 := by
  norm_num [P, D, t, membershipSeries, Finset.filter_singleton]

end IntervalWidthOne
