import Mathlib

/-!
# Membership and truncation for interval generators

The polynomial is constructed from sums of lists of generators. Its interval endpoint
description and the geometric congruence are consequences of that membership definition.
-/

open scoped BigOperators
open Polynomial

namespace IntervalMembership

/-- A sum of a list of generators from the full interval `[m, m+h]`. -/
def Member (m h n : ℕ) : Prop :=
  ∃ l : List ℕ, (∀ a ∈ l, m ≤ a ∧ a ≤ m + h) ∧ l.sum = n

/-- Membership with a specified number of generators, counted with repetition. -/
def LengthMember (m h j n : ℕ) : Prop :=
  ∃ l : List ℕ, l.length = j ∧ (∀ a ∈ l, m ≤ a ∧ a ≤ m + h) ∧ l.sum = n

theorem member_iff_exists_length {m h n : ℕ} :
    Member m h n ↔ ∃ j, LengthMember m h j n := by
  constructor
  · rintro ⟨l, hl, hs⟩
    exact ⟨l.length, l, rfl, hl, hs⟩
  · rintro ⟨_, l, _, hl, hs⟩
    exact ⟨l, hl, hs⟩

@[simp] theorem member_zero (m h : ℕ) : Member m h 0 :=
  ⟨[], by simp, rfl⟩

/-- The first length whose interval meets or is adjacent to the next one. -/
def t (m h : ℕ) : ℕ := (m - 2) / h + 1

/-- The proposed conductor. -/
def D (m h : ℕ) : ℕ := t m h * m

/-- The membership series restricted to exponents below `N`. -/
noncomputable def membershipSeries (m h N : ℕ) : Polynomial ℂ := by
  classical
  exact ∑ n ∈ (Finset.range N).filter (Member m h), X ^ n

/-- The coefficient differences of the membership series with its constant-one tail. -/
noncomputable def P (m h : ℕ) : Polynomial ℂ :=
  (1 - X) * membershipSeries m h (D m h) + X ^ D m h

/-- The interior monomials in the geometric numerator. -/
noncomputable def U (m h : ℕ) : Polynomial ℂ :=
  ∑ i ∈ Finset.range (h - 1), X ^ (m + 1 + i)

/-- Sums of exactly `j` generators form the full interval from `j*m` to `j*(m+h)`. -/
theorem lengthMember_iff {m h j n : ℕ} :
    LengthMember m h j n ↔ j * m ≤ n ∧ n ≤ j * (m + h) := by
  induction j generalizing n with
  | zero =>
    constructor
    · rintro ⟨l, hl, _, rfl⟩
      simp [List.length_eq_zero_iff.mp hl]
    · rintro ⟨_, hn⟩
      have hn0 : n = 0 := by simpa using hn
      exact ⟨[], rfl, by simp, hn0.symm⟩
  | succ j ih =>
    constructor
    · rintro ⟨l, hl, ha, hs⟩
      cases l with
      | nil => simp at hl
      | cons a l =>
        have hlen : l.length = j := by simpa using hl
        have hgen : m ≤ a ∧ a ≤ m + h := ha a (by simp)
        have htail : ∀ b ∈ l, m ≤ b ∧ b ≤ m + h :=
          fun b hb ↦ ha b (List.mem_cons_of_mem a hb)
        have hbounds := ih.mp ⟨l, hlen, htail, rfl⟩
        simp only [List.sum_cons] at hs
        simp only [Nat.succ_mul]
        omega
    · rintro ⟨hlo, hhi⟩
      let a := m + min h (n - (j + 1) * m)
      have ha : m ≤ a ∧ a ≤ m + h := by dsimp [a]; omega
      have htail : j * m ≤ n - a ∧ n - a ≤ j * (m + h) := by
        dsimp [a]
        simp only [Nat.add_mul, one_mul] at hlo hhi ⊢
        have hj : j * m ≤ j * (m + h) := Nat.mul_le_mul_left j (by omega)
        omega
      obtain ⟨l, hl, hgen, hs⟩ := ih.mpr htail
      have han : a ≤ n := by
        dsimp [a]
        rw [Nat.add_mul, one_mul] at hlo ⊢
        omega
      refine ⟨a :: l, by simp [hl], ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        · exact hgen b hb
      · simp only [List.sum_cons, hs]
        omega

/-- The short lengths are exactly the lengths followed by a gap. -/
theorem lt_t_iff {m h j : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    j < t m h ↔ j * h < m - 1 := by
  rw [t, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (by omega : 0 < h)]
  omega

theorem length_end_succ_lt_of_lt_t {m h j : ℕ} (hh : 3 ≤ h) (hm : h < m)
    (hj : j < t m h) : j * (m + h) + 1 < (j + 1) * m := by
  have hgap := (lt_t_iff hh hm).mp hj
  simp only [Nat.mul_add, Nat.add_mul, one_mul]
  omega

theorem le_mul_of_t_le {m h j : ℕ} (hh : 3 ≤ h) (hm : h < m)
    (hj : t m h ≤ j) : m - 1 ≤ j * h :=
  le_of_not_gt (fun hgap ↦ (Nat.not_lt_of_ge hj) ((lt_t_iff hh hm).mpr hgap))

theorem D_pos {m h : ℕ} (hm : 0 < m) : 0 < D m h := by
  exact Nat.mul_pos (Nat.succ_pos _) hm

/-- Every integer at or above the conductor belongs to the generated semigroup. -/
theorem member_of_D_le {m h n : ℕ} (hh : 3 ≤ h) (hm : h < m) (hn : D m h ≤ n) :
    Member m h n := by
  have hmpos : 0 < m := by omega
  have ht : t m h ≤ n / m := (Nat.le_div_iff_mul_le hmpos).mpr hn
  have hspan := le_mul_of_t_le hh hm ht
  have hmod := Nat.mod_lt n hmpos
  have hdecomp := Nat.mod_add_div n m
  rw [Nat.mul_comm m (n / m)] at hdecomp
  refine member_iff_exists_length.mpr ⟨n / m, lengthMember_iff.mpr ?_⟩
  rw [Nat.mul_add]
  omega

/-- The conductor's predecessor is a gap. -/
theorem not_member_D_sub_one {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    ¬ Member m h (D m h - 1) := by
  intro hn
  obtain ⟨j, hj⟩ := member_iff_exists_length.mp hn
  obtain ⟨hlo, hhi⟩ := lengthMember_iff.mp hj
  have hDpos := D_pos (h := h) (by omega : 0 < m)
  have hjt : j < t m h := by
    by_contra! hjt
    have := Nat.mul_le_mul_right m hjt
    change D m h ≤ j * m at this
    omega
  have hsep := length_end_succ_lt_of_lt_t hh hm hjt
  have hnext : (j + 1) * m ≤ D m h := Nat.mul_le_mul_right m (by omega)
  omega

/-- The conductor is the least bound from which all integers are members. -/
theorem conductor {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    IsLeast {c : ℕ | ∀ n, c ≤ n → Member m h n} (D m h) := by
  refine ⟨fun _ hn ↦ member_of_D_le hh hm hn, ?_⟩
  intro c hc
  change ∀ n, c ≤ n → Member m h n at hc
  by_contra! hlt
  exact not_member_D_sub_one hh hm (hc (D m h - 1) (by omega))

private theorem lengthMember_unique_of_lt_t {m h j k n : ℕ} (hh : 3 ≤ h) (hm : h < m)
    (hjt : j < t m h) (hj : LengthMember m h j n) (hk : LengthMember m h k n) :
    k ≤ j := by
  by_contra! hjk
  have hsep := length_end_succ_lt_of_lt_t hh hm hjt
  have hnext : (j + 1) * m ≤ k * m := Nat.mul_le_mul_right m hjk
  have hhi := (lengthMember_iff.mp hj).2
  have hlo := (lengthMember_iff.mp hk).1
  omega

/-- Below the truncation bound, every member has a unique possible list length. -/
theorem existsUnique_lengthMember_of_lt_cutoff {m h n : ℕ} (hh : 3 ≤ h) (hm : h < m)
    (hn : n < D m h + m) (hs : Member m h n) : ∃! j, LengthMember m h j n := by
  have hbound (j : ℕ) (hj : LengthMember m h j n) : j ≤ t m h := by
    by_contra! hlt
    have hnext : (t m h + 1) * m ≤ j * m := Nat.mul_le_mul_right m hlt
    rw [Nat.add_mul, one_mul, ← D] at hnext
    have hlo := (lengthMember_iff.mp hj).1
    omega
  obtain ⟨j, hj⟩ := member_iff_exists_length.mp hs
  refine ⟨j, hj, fun k hk ↦ ?_⟩
  rcases lt_trichotomy j k with hlt | heq | hgt
  · have := lengthMember_unique_of_lt_t hh hm (hlt.trans_le (hbound k hk)) hj hk
    omega
  · exact heq.symm
  · have := lengthMember_unique_of_lt_t hh hm (hgt.trans_le (hbound j hj)) hk hj
    omega

private theorem coeff_sum_X_pow (s : Finset ℕ) (n : ℕ) :
    (∑ i ∈ s, (X : Polynomial ℂ) ^ i).coeff n = if n ∈ s then 1 else 0 := by
  simp only [finsetSum_coeff, coeff_X_pow, Finset.sum_ite_eq]

open scoped Classical in
theorem coeff_membershipSeries (m h N n : ℕ) :
    (membershipSeries m h N).coeff n = (if n < N ∧ Member m h n then 1 else 0) := by
  simp only [membershipSeries, coeff_sum_X_pow, Finset.mem_filter, Finset.mem_range]

@[simp] theorem coeff_P_zero {m h : ℕ} (hm : 0 < m) : (P m h).coeff 0 = 1 := by
  rw [P, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_mul_zero, sub_zero,
    coeff_membershipSeries, coeff_X_pow]
  have hD := D_pos (h := h) hm
  simp [hD, hD.ne]

/-- The constant coefficient of the original polynomial is one. -/
@[simp] theorem eval_P_zero {m h : ℕ} (hm : 0 < m) : (P m h).eval 0 = 1 := by
  rw [← coeff_zero_eq_eval_zero, coeff_P_zero hm]

open scoped Classical in
/-- Each positive-degree coefficient is the difference of consecutive membership indicators. -/
theorem coeff_P_succ {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) (n : ℕ) :
    (P m h).coeff (n + 1) =
      (if Member m h (n + 1) then 1 else 0) - (if Member m h n then 1 else 0) := by
  rw [P, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_mul, coeff_membershipSeries,
    coeff_membershipSeries, coeff_X_pow]
  by_cases hn : n < D m h
  · by_cases hs : n + 1 < D m h
    · simp [hn, hs, hs.ne]
    · have heq : n + 1 = D m h := by omega
      have hmem : Member m h (D m h) := member_of_D_le hh hm le_rfl
      simp [hn, heq, hmem, sub_eq_add_neg, add_comm]
  · have hs : D m h < n + 1 := by omega
    have hmem := member_of_D_le hh hm (le_of_not_gt hn)
    have hmem' := member_of_D_le hh hm hs.le
    simp [hn, hs.not_gt, hs.ne', hmem, hmem']

theorem coeff_P_D {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) : (P m h).coeff (D m h) = 1 := by
  classical
  have hsucc : D m h - 1 + 1 = D m h := by
    have := D_pos (h := h) (by omega : 0 < m)
    omega
  simpa [hsucc, member_of_D_le hh hm le_rfl, not_member_D_sub_one hh hm] using
    coeff_P_succ hh hm (D m h - 1)

theorem natDegree_P {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) : (P m h).natDegree = D m h := by
  classical
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    obtain ⟨a, rfl⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    rw [coeff_P_succ hh hm]
    have hmem := member_of_D_le hh hm (show D m h ≤ a by omega)
    simp [hmem, member_of_D_le hh hm hn.le]
  · exact le_natDegree_of_ne_zero (by rw [coeff_P_D hh hm]; exact one_ne_zero)

theorem monic_P {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) : (P m h).Monic := by
  change (P m h).coeff (P m h).natDegree = 1
  rw [natDegree_P hh hm, coeff_P_D hh hm]

/-- The part of the membership series below the conductor is the sum of disjoint intervals. -/
theorem membershipSeries_D_eq_sum_intervals {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    membershipSeries m h (D m h) =
      ∑ j ∈ Finset.range (t m h), ∑ i ∈ Finset.Ico (j * m) (j * (m + h) + 1), X ^ i := by
  classical
  ext n
  rw [coeff_membershipSeries, finsetSum_coeff]
  simp only [coeff_sum_X_pow, Finset.mem_Ico]
  by_cases hn : n < D m h ∧ Member m h n
  · obtain ⟨j, hj, huniq⟩ :=
      existsUnique_lengthMember_of_lt_cutoff hh hm (by omega) hn.2
    obtain ⟨hlo, hhi⟩ := lengthMember_iff.mp hj
    have hjt : j < t m h := by
      by_contra! hge
      have hle : D m h ≤ j * m := Nat.mul_le_mul_right m hge
      omega
    rw [if_pos hn, Finset.sum_eq_single j]
    · simp [hlo, Nat.lt_succ_of_le hhi]
    · intro k _ hk
      exact if_neg (fun ⟨ha, hb⟩ ↦ hk (huniq k (lengthMember_iff.mpr ⟨ha, by omega⟩)))
    · intro hnot
      exact (hnot (Finset.mem_range.mpr hjt)).elim
  · rw [if_neg hn]
    symm
    refine Finset.sum_eq_zero fun j hj ↦ if_neg fun ⟨hlo, hhi⟩ ↦ hn ⟨?_, ?_⟩
    · have hjt := Finset.mem_range.mp hj
      have hsep := length_end_succ_lt_of_lt_t hh hm hjt
      have hnext : (j + 1) * m ≤ D m h := Nat.mul_le_mul_right m hjt
      omega
    · exact member_iff_exists_length.mpr ⟨j, lengthMember_iff.mpr ⟨hlo, by omega⟩⟩

/-- Before the conductor each interval contributes an initial and a terminal monomial.
The constant-one tail contributes the monomial at the conductor. -/
theorem P_eq_interval_endpoints {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    P m h =
      (∑ j ∈ Finset.range (t m h), (X ^ (j * m) - X ^ (j * (m + h) + 1))) + X ^ D m h := by
  rw [P, membershipSeries_D_eq_sum_intervals hh hm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]
  apply geom_sum_Ico_mul_neg
  exact (Nat.mul_le_mul_left j (Nat.le_add_right m h)).trans (Nat.le_succ _)

theorem cutoff_le_last_end {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    D m h + m ≤ t m h * (m + h) + 1 := by
  have hspan := le_mul_of_t_le hh hm (j := t m h) le_rfl
  rw [D, Nat.mul_add]
  omega

/-- Truncating the signed interval endpoint series at the last relevant length gives
the same coefficients as `P` in degrees below `D + m`. -/
theorem interval_endpoints_dvd {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    (X : Polynomial ℂ) ^ (D m h + m) ∣ P m h -
      ∑ j ∈ Finset.range (t m h + 1), (X ^ (j * m) - X ^ (j * (m + h) + 1)) := by
  rw [P_eq_interval_endpoints hh hm, Finset.sum_range_succ, ← D]
  have hpow : (X : Polynomial ℂ) ^ (D m h + m) ∣ X ^ (t m h * (m + h) + 1) :=
    pow_dvd_pow X (cutoff_le_last_end hh hm)
  convert hpow using 1
  ring

private theorem P_eq_geom_sums {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    P m h =
      (∑ j ∈ Finset.range (t m h + 1), (X ^ m) ^ j) -
        X * ∑ j ∈ Finset.range (t m h), (X ^ (m + h)) ^ j := by
  calc
    P m h = ((∑ j ∈ Finset.range (t m h), X ^ (j * m)) + X ^ D m h) -
        X * ∑ j ∈ Finset.range (t m h), X ^ (j * (m + h)) := by
      rw [P_eq_interval_endpoints hh hm, Finset.sum_sub_distrib, Finset.mul_sum]
      simp_rw [pow_succ', add_sub_right_comm]
    _ = _ := by
      rw [Finset.sum_range_succ]
      simp only [D, ← pow_mul, Nat.mul_comm m, Nat.mul_comm (m + h)]

theorem geometric_numerator (m : ℕ) {h : ℕ} (hh : 1 ≤ h) :
    (1 - (X : Polynomial ℂ)) * (1 + U m h) = (1 - X ^ (m + h)) - X * (1 - X ^ m) := by
  have hsum : U m h = X ^ (m + 1) * ∑ i ∈ Finset.range (h - 1), X ^ i := by
    simp only [U, Finset.mul_sum, pow_add]
  calc
    (1 - X) * (1 + U m h) =
        (1 - X) + X ^ (m + 1) * ((1 - X) * ∑ i ∈ Finset.range (h - 1), X ^ i) := by
      rw [hsum]
      ring
    _ = (1 - X) + X ^ (m + 1) * (1 - X ^ (h - 1)) := by rw [mul_neg_geom_sum]
    _ = _ := by
      rw [mul_sub, mul_one, ← pow_add, show m + 1 + (h - 1) = m + h by omega, pow_succ]
      ring

/-- Multiplying by the geometric denominators leaves two explicit tail terms. -/
theorem geometric_remainder {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    P m h * (1 - X ^ m) * (1 - X ^ (m + h)) - (1 - X) * (1 + U m h) =
      -(X ^ (D m h + m) * (1 - X ^ (m + h))) +
        X ^ (t m h * (m + h) + 1) * (1 - X ^ m) := by
  rw [P_eq_geom_sums hh hm, geometric_numerator m (by omega : 1 ≤ h)]
  let a : Polynomial ℂ := X ^ m
  let b : Polynomial ℂ := X ^ (m + h)
  let A := ∑ j ∈ Finset.range (t m h + 1), a ^ j
  let B := ∑ j ∈ Finset.range (t m h), b ^ j
  change (A - X * B) * (1 - a) * (1 - b) - ((1 - b) - X * (1 - a)) = _
  calc
    _ = A * (1 - a) * (1 - b) - X * (B * (1 - b)) * (1 - a) -
        ((1 - b) - X * (1 - a)) := by ring
    _ = -(a ^ (t m h + 1) * (1 - b)) + X * b ^ t m h * (1 - a) := by
      dsimp only [A, B]
      rw [geom_sum_mul_neg, geom_sum_mul_neg]
      ring
    _ = _ := by
      have ha : a ^ (t m h + 1) = X ^ (D m h + m) := by
        dsimp only [a]
        rw [← pow_mul, Nat.mul_comm m, Nat.add_mul, one_mul, D]
      have hb : X * b ^ t m h = X ^ (t m h * (m + h) + 1) := by
        dsimp only [b]
        rw [← pow_mul, Nat.mul_comm (m + h) (t m h), pow_succ']
      rw [ha, hb]

/-- The cleared geometric identity holds in every coefficient below `D + m`. -/
theorem geometric_dvd {m h : ℕ} (hh : 3 ≤ h) (hm : h < m) :
    (X : Polynomial ℂ) ^ (D m h + m) ∣
      P m h * (1 - X ^ m) * (1 - X ^ (m + h)) - (1 - X) * (1 + U m h) := by
  rw [geometric_remainder hh hm]
  exact dvd_add (dvd_neg.mpr (dvd_mul_right _ _))
    (dvd_mul_of_dvd_left (pow_dvd_pow X (cutoff_le_last_end hh hm)) _)

end IntervalMembership
