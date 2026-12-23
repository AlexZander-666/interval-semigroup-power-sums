import IntervalOriginal

/-!
# Width reduction and the low-width cases for interval semigroups

The statements use the full interval membership and series of the frozen formalization.
-/

namespace IntervalClassification

open IntervalMembership IntervalOriginal

private theorem member_iff_exists_bounds {m h n : ℕ} :
    Member m h n ↔ ∃ j, j * m ≤ n ∧ n ≤ j * (m + h) :=
  member_iff_exists_length.trans (exists_congr fun _ ↦ lengthMember_iff)

/-- Membership is determined by the remainder and quotient by the least generator. -/
theorem member_iff_mod_le {m h n : ℕ} (hm : 0 < m) :
    Member m h n ↔ n % m ≤ (n / m) * h := by
  rw [member_iff_exists_bounds]
  have hdiv : n % m + (n / m) * m = n := Nat.mod_add_div' n m
  constructor
  · rintro ⟨j, hlo, hhi⟩
    have hj := (Nat.le_div_iff_mul_le hm).mpr hlo
    have hupper := hhi.trans (Nat.mul_le_mul_right (m + h) hj)
    rw [Nat.mul_add] at hupper
    omega
  · intro hn
    exact ⟨n / m, by omega, by rw [Nat.mul_add]; omega⟩

private theorem member_iff_of_large_width {m h n : ℕ} (hm : 0 < m) (hh : m - 1 ≤ h) :
    Member m h n ↔ n = 0 ∨ m ≤ n := by
  rw [member_iff_mod_le hm]
  constructor
  · intro hn
    by_cases hnm : n < m
    · left
      simpa [Nat.mod_eq_of_lt hnm, Nat.div_eq_of_lt hnm] using hn
    · exact Or.inr (le_of_not_gt hnm)
  · rintro (rfl | hn)
    · simp
    · have hdiv : 1 ≤ n / m :=
        (Nat.le_div_iff_mul_le hm).mpr (by simpa using hn)
      have hmod := Nat.mod_lt n hm
      calc
        n % m ≤ m - 1 := by omega
        _ = 1 * (m - 1) := by simp
        _ ≤ (n / m) * h := Nat.mul_le_mul hdiv hh

/-- Generators greater than `2*m-1` do not change membership. -/
theorem member_min {m h n : ℕ} (hm : 0 < m) :
    Member m h n ↔ Member m (min h (m - 1)) n := by
  by_cases hh : h ≤ m - 1
  · rw [min_eq_left hh]
  · have hwide : m - 1 ≤ h := by omega
    rw [min_eq_right hwide, member_iff_of_large_width hm hwide,
      member_iff_of_large_width hm le_rfl]

/-- Reducing the width leaves the generated additive submonoid unchanged. -/
theorem closure_Icc_min {m h : ℕ} (hm : 0 < m) :
    AddSubmonoid.closure (Set.Icc m (m + h)) =
      AddSubmonoid.closure (Set.Icc m (m + min h (m - 1))) := by
  ext n
  simpa only [← member_iff_mem_closure_Icc] using (member_min (h := h) (n := n) hm)

theorem memberSeries_min {m h : ℕ} (hm : 0 < m) :
    memberSeries m h = memberSeries m (min h (m - 1)) := by
  ext n
  simp only [coeff_memberSeries]
  congr 1
  exact propext (member_min hm)

/-- With least generator one, every natural number is a member. -/
@[simp] theorem member_one (h n : ℕ) : Member 1 h n := by
  rw [member_iff_mod_le Nat.one_pos]
  simp [Nat.mod_one]

/-- The numerator of the entire membership series for least generator one is one. -/
theorem numerator_one (h : ℕ) :
    (1 - PowerSeries.X) * memberSeries 1 h = 1 := by
  ext n
  cases n with
  | zero =>
    simp [sub_mul]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp
  | succ n => simp [sub_mul]

/-- Even elements of the interval are twice members of the width-one semigroup. -/
theorem member_even_width_two_at_even (a q : ℕ) :
    Member (2 * a) 2 (2 * q) ↔ Member a 1 q := by
  rw [member_iff_exists_bounds, member_iff_exists_bounds]
  apply exists_congr
  intro j
  rw [show j * (2 * a) = 2 * (j * a) by ring,
    show j * (2 * a + 2) = 2 * (j * (a + 1)) by ring]
  omega

/-- An odd sum with positive list length comes from removing one middle generator. -/
private theorem odd_interval_bounds (a j q : ℕ) :
    (j + 1) * (2 * a) ≤ 2 * q + 1 ∧ 2 * q + 1 ≤ (j + 1) * (2 * a + 2) ↔
      a ≤ q ∧ j * a ≤ q - a ∧ q - a ≤ j * (a + 1) := by
  rw [show (j + 1) * (2 * a) = 2 * (j * a) + 2 * a by ring,
    show (j + 1) * (2 * a + 2) = 2 * (j * (a + 1)) + 2 * a + 2 by ring]
  omega

/-- Membership at an odd integer is membership in the shifted, doubled width-one semigroup. -/
theorem member_even_width_two_at_odd (a q : ℕ) :
    Member (2 * a) 2 (2 * q + 1) ↔ a ≤ q ∧ Member a 1 (q - a) := by
  rw [member_iff_exists_bounds, member_iff_exists_bounds]
  constructor
  · rintro ⟨j, hlo, hhi⟩
    cases j with
    | zero => simp at hhi
    | succ j =>
      obtain ⟨ha, hl, hu⟩ := (odd_interval_bounds a j q).mp ⟨hlo, hhi⟩
      exact ⟨ha, j, hl, hu⟩
  · rintro ⟨ha, j, hlo, hhi⟩
    exact ⟨j + 1, (odd_interval_bounds a j q).mpr ⟨ha, hlo, hhi⟩⟩

/-- The two displayed parts of the even-width-two decomposition have opposite parity. -/
theorem even_width_two_disjoint (a : ℕ) :
    Disjoint {n : ℕ | ∃ b, Member a 1 b ∧ n = 2 * b}
      {n : ℕ | ∃ b, Member a 1 b ∧ n = 2 * a + 1 + 2 * b} := by
  rw [Set.disjoint_left]
  rintro n ⟨b, _, hb⟩ ⟨c, _, hc⟩
  omega

/-- The semigroup on three consecutive integers starting at `2*a` is the stated disjoint union. -/
theorem member_even_width_two (a n : ℕ) :
    Member (2 * a) 2 n ↔
      (∃ b, Member a 1 b ∧ n = 2 * b) ∨
      (∃ b, Member a 1 b ∧ n = 2 * a + 1 + 2 * b) := by
  obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [member_even_width_two_at_even]
    constructor
    · exact fun hq ↦ Or.inl ⟨q, hq, rfl⟩
    · rintro (⟨b, hb, heq⟩ | ⟨b, hb, heq⟩)
      · rwa [show q = b by omega]
      · omega
  · rw [member_even_width_two_at_odd]
    constructor
    · rintro ⟨ha, hq⟩
      exact Or.inr ⟨q - a, hq, by omega⟩
    · rintro (⟨b, hb, heq⟩ | ⟨b, hb, heq⟩)
      · omega
      · exact ⟨by omega, by rwa [show q - a = b by omega]⟩

/-- An interval of width one generates exactly the submonoid on the two endpoints. -/
theorem member_width_one_iff {a n : ℕ} :
    Member a 1 n ↔ n ∈ AddSubmonoid.closure ({a, a + 1} : Set ℕ) := by
  rw [member_iff_mem_closure_Icc]
  have hset : Set.Icc a (a + 1) = ({a, a + 1} : Set ℕ) := by
    ext x
    simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  rw [hset]

private theorem odd_width_two_D (a : ℕ) (ha : 0 < a) :
    D (2 * a + 1) 2 = a * (2 * a + 1) := by
  unfold D
  congr 1
  unfold t
  omega

private theorem odd_width_two_D_ge_three (a : ℕ) (ha : 0 < a) :
    3 ≤ D (2 * a + 1) 2 := by
  rw [odd_width_two_D a ha]
  calc
    3 ≤ 2 * a + 1 := by omega
    _ = 1 * (2 * a + 1) := by simp
    _ ≤ a * (2 * a + 1) := Nat.mul_le_mul_right _ ha

private theorem odd_width_two_tail {a n : ℕ} (ha : 0 < a)
    (hn : D (2 * a + 1) 2 ≤ n) : Member (2 * a + 1) 2 n := by
  rw [odd_width_two_D a ha] at hn
  have hm : 0 < 2 * a + 1 := by omega
  rw [member_iff_mod_le hm]
  have hdiv := (Nat.le_div_iff_mul_le hm).mpr hn
  have hmod := Nat.mod_lt n hm
  omega

/-- For odd least generator at least three, the two integers before the conductor are gaps. -/
theorem odd_width_two_top_gaps {a k : ℕ} (ha : 0 < a) (hk : 0 < k) (hk' : k ≤ 2) :
    ¬ Member (2 * a + 1) 2 (D (2 * a + 1) 2 - k) := by
  have hlarge := odd_width_two_D_ge_three a ha
  rw [odd_width_two_D a ha] at hlarge ⊢
  intro hn
  obtain ⟨j, hlo, hhi⟩ := member_iff_exists_bounds.mp hn
  have hj : j < a := by
    by_contra! hja
    have hle := Nat.mul_le_mul_right (2 * a + 1) hja
    omega
  have hnext := Nat.mul_le_mul_right (2 * a + 1) (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hnext
  rw [show j * (2 * a + 1 + 2) = j * (2 * a + 1) + 2 * j by ring] at hhi
  omega

/-- The conductor of the odd width-two interval is `a*(2*a+1)`. -/
theorem odd_width_two_conductor {a : ℕ} (ha : 0 < a) :
    IsLeast {c : ℕ | ∀ n, c ≤ n → Member (2 * a + 1) 2 n} (a * (2 * a + 1)) := by
  rw [← odd_width_two_D a ha]
  refine ⟨fun _ hn ↦ odd_width_two_tail ha hn, ?_⟩
  intro c hc
  change ∀ n, c ≤ n → Member (2 * a + 1) 2 n at hc
  by_contra! hlt
  exact odd_width_two_top_gaps ha Nat.one_pos (by decide) (hc _ (by omega))

open scoped Classical in
private theorem coeff_P_succ_of_tail {m h : ℕ} (htail : ∀ {n}, D m h ≤ n → Member m h n)
    (n : ℕ) :
    (P m h).coeff (n + 1) =
      (if Member m h (n + 1) then 1 else 0) - (if Member m h n then 1 else 0) := by
  rw [P, sub_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_mul,
    coeff_membershipSeries, coeff_membershipSeries, Polynomial.coeff_X_pow]
  by_cases hn : n < D m h
  · by_cases hs : n + 1 < D m h
    · simp [hn, hs, hs.ne]
    · have heq : n + 1 = D m h := by omega
      simp [hn, heq, htail le_rfl, sub_eq_add_neg, add_comm]
  · have hs : D m h < n + 1 := by omega
    simp [hn, hs.not_gt, hs.ne', htail (le_of_not_gt hn), htail hs.le]

/-- The odd width-two polynomial is the numerator of the full membership series. -/
theorem odd_width_two_numerator {a : ℕ} (ha : 0 < a) :
    ((P (2 * a + 1) 2 : Polynomial ℂ) : PowerSeries ℂ) =
      (1 - PowerSeries.X) * memberSeries (2 * a + 1) 2 := by
  refine PowerSeries.ext (fun n ↦ ?_)
  cases n with
  | zero =>
    have hm : 0 < 2 * a + 1 := by omega
    simp [memberSeries, coeff_P_zero hm]
  | succ n =>
    simp [sub_mul, coeff_P_succ_of_tail (odd_width_two_tail ha)]

/-- The coefficient at the conductor of the odd width-two polynomial is one. -/
theorem odd_width_two_coeff_conductor {a : ℕ} (ha : 0 < a) :
    (P (2 * a + 1) 2).coeff (D (2 * a + 1) 2) = 1 := by
  have hD := odd_width_two_D_ge_three a ha
  have hsucc : D (2 * a + 1) 2 - 1 + 1 = D (2 * a + 1) 2 := by omega
  simpa [hsucc, odd_width_two_tail ha le_rfl, odd_width_two_top_gaps ha Nat.one_pos (by decide)]
    using coeff_P_succ_of_tail (odd_width_two_tail ha) (D (2 * a + 1) 2 - 1)

/-- The odd width-two polynomial has degree equal to the least conductor. -/
theorem odd_width_two_degree {a : ℕ} (ha : 0 < a) :
    (P (2 * a + 1) 2).natDegree = D (2 * a + 1) 2 := by
  apply le_antisymm
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
    rw [coeff_P_succ_of_tail (odd_width_two_tail ha)]
    simp [odd_width_two_tail ha (show D (2 * a + 1) 2 ≤ j by omega),
      odd_width_two_tail ha hn.le]
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [odd_width_two_coeff_conductor ha]
    exact one_ne_zero

theorem odd_width_two_monic {a : ℕ} (ha : 0 < a) :
    (P (2 * a + 1) 2).Monic := by
  change (P (2 * a + 1) 2).coeff (P (2 * a + 1) 2).natDegree = 1
  rw [odd_width_two_degree ha, odd_width_two_coeff_conductor ha]

theorem odd_width_two_coeff_one {a : ℕ} (ha : 0 < a) :
    (P (2 * a + 1) 2).coeff 1 = -1 := by
  have hm : 0 < 2 * a + 1 := by omega
  have h1 : 1 < 2 * a + 1 := by omega
  have hnotone : ¬ Member (2 * a + 1) 2 1 := by
    rw [member_iff_mod_le hm]
    simp [Nat.mod_eq_of_lt h1, Nat.div_eq_of_lt h1]
  simpa [hnotone] using coeff_P_succ_of_tail (odd_width_two_tail ha) 0

theorem odd_width_two_nextCoeff {a : ℕ} (ha : 0 < a) :
    (P (2 * a + 1) 2).nextCoeff = 0 := by
  have hD := odd_width_two_D_ge_three a ha
  have hp : 0 < (P (2 * a + 1) 2).natDegree := by
    rw [odd_width_two_degree ha]
    omega
  have hsucc : D (2 * a + 1) 2 - 2 + 1 = D (2 * a + 1) 2 - 1 := by omega
  have hgap1 := odd_width_two_top_gaps ha (k := 1) (by decide) (by decide)
  have hgap2 := odd_width_two_top_gaps ha (k := 2) (by decide) (by decide)
  rw [Polynomial.nextCoeff_of_natDegree_pos hp, odd_width_two_degree ha]
  simpa [hsucc, hgap1, hgap2] using
    coeff_P_succ_of_tail (odd_width_two_tail ha) (D (2 * a + 1) 2 - 2)

/-- The odd width-two numerator fails reciprocity already at its linear coefficient. -/
theorem odd_width_two_not_reciprocal {a : ℕ} (ha : 0 < a) :
    (P (2 * a + 1) 2).reverse ≠ P (2 * a + 1) 2 := by
  intro heq
  have hc := congrArg (fun p : Polynomial ℂ ↦ p.coeff 1) heq
  change (P (2 * a + 1) 2).reverse.coeff 1 = (P (2 * a + 1) 2).coeff 1 at hc
  rw [Polynomial.coeff_one_reverse, odd_width_two_nextCoeff ha, odd_width_two_coeff_one ha] at hc
  norm_num at hc

end IntervalClassification
