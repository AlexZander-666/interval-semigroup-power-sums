import IntervalGhost

/-! Extracting a sparse coefficient of the logarithm of a formal unit. -/

noncomputable section

namespace IntervalLog

open PowerSeries
abbrev Series := PowerSeries ℂ

theorem deriv_log_mul : derivative ℂ (log ℂ) * (1 + X : Series) = 1 := by
  ext n
  cases n <;> simp [mul_add, deriv_log, coeff_mk, coeff_succ_mul_X, pow_succ]


theorem chain_mul (u : Series) (hu : constantCoeff u = 0) :
    derivative ℂ ((log ℂ).subst u) * (1 + u) = derivative ℂ u := by
  have hs : HasSubst u := HasSubst.of_constantCoeff_zero' hu
  have h := congrArg (substAlgHom (R := ℂ) hs) deriv_log_mul
  simp only [map_mul, map_add, map_one, substAlgHom_X] at h
  rw [derivative_subst hs]
  rw [← coe_substAlgHom hs]
  linear_combination (derivative ℂ u) * h


theorem coeff_log_single (u : Series) (hu : constantCoeff u = 0) (t k : ℕ)
    (hz : ∀ j ≠ t, coeff k (u^j) = 0) :
    coeff k ((log ℂ).subst u) = coeff t (log ℂ) * coeff k (u^t) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hu), finsum_eq_single _ t]
  · rfl
  · intro j hj
    simp [hz j hj]


theorem ghost_one_add (u : Series) (hu : constantCoeff u = 0) :
    IntervalGhost.ghost (1+u) = -IntervalGhost.euler ((log ℂ).subst u) := by
  have hn : constantCoeff (1+u) ≠ 0 := by simp [hu]
  apply mul_right_cancel₀ (show (1+u) ≠ 0 from fun h ↦ hn (by simp [h]))
  rw [IntervalGhost.ghost_mul_self _ hn]
  simp only [IntervalGhost.euler, map_add, Derivation.map_one_eq_zero, zero_add]
  linear_combination X * chain_mul u hu


theorem geometric_ghost (a : ℕ) (ha : a ≠ 0) (k : ℕ) (hk : k ≠ 0) :
    coeff k (IntervalGhost.ghost (1 - X^a : Series)) = if a ∣ k then (a : ℂ) else 0 := by
  let v : Series := (mk (1 : ℕ → ℂ)).subst ((X : Series)^a)
  have hs : HasSubst ((X : Series)^a) := .X_pow ha
  have hv : v * (1-X^a) = 1 := by
    have h := congrArg (substAlgHom (R := ℂ) hs) (mk_one_mul_one_sub_eq_one ℂ)
    simpa only [map_mul, map_sub, map_one, substAlgHom_X, coe_substAlgHom, v] using h
  have h0 : constantCoeff (1-X^a : Series) ≠ 0 := by simp [ha]
  have he : IntervalGhost.euler (X^a : Series) = C (a : ℂ) * X^a := by
    ext i
    rw [IntervalGhost.coeff_euler, coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp_all
  have hg : IntervalGhost.ghost (1-X^a : Series) = C (a : ℂ) * (v-1) := by
    apply mul_right_cancel₀ (show (1-X^a : Series) ≠ 0 from fun h ↦ h0 (by simp [h]))
    rw [IntervalGhost.ghost_mul_self _ h0]
    have h : IntervalGhost.euler (1-X^a : Series) = - IntervalGhost.euler (X^a : Series) := by
      simp [IntervalGhost.euler, Derivation.map_one_eq_zero]
    rw [h, he]
    linear_combination -C (a : ℂ) * hv
  rw [hg, coeff_C_mul, map_sub, coeff_one, if_neg hk]
  simp [v, coeff_subst_X_pow ha, coeff_mk]


theorem sparse_ghost (u : Series) (hu : constantCoeff u = 0) (t k : ℕ) (ht : 0 < t)
    (hc : ∀ j ≤ k, coeff k (u^j) = if j = t then (t : ℂ) else 0) (htk : t ≤ k) :
    coeff k (IntervalGhost.ghost (1+u)) = (-1 : ℂ)^t * k := by
  have hz (j : ℕ) (hjt : j ≠ t) : coeff k (u^j) = 0 := by
    by_cases hj : j ≤ k
    · simp [hc j hj, hjt]
    · apply X_pow_dvd_iff.mp (show (X : Series)^j ∣ u^j from
        pow_dvd_pow_of_dvd (X_dvd_iff.mpr hu) j) k (by omega)
  rw [ghost_one_add u hu, map_neg, IntervalGhost.coeff_euler, coeff_log_single u hu t k hz,
    hc t htk, if_pos rfl, coeff_log, if_neg (Nat.ne_of_gt ht)]
  push_cast
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp
  ring


/-- Recover the witness for the original series from the truncated interval identity. -/
theorem interval_identity (p u : Series) (m h t k T : ℕ)
    (hp : constantCoeff p = 1) (hu : constantCoeff u = 0)
    (hm : m ≠ 0) (hk : k ≠ 0) (ht : 0 < t) (htk : t ≤ k) (hkT : k < T)
    (hmk : ¬ m ∣ k) (hmhk : ¬ m+h ∣ k)
    (hc : ∀ j ≤ k, coeff k (u^j) = if j = t then (t : ℂ) else 0)
    (hd : X^T ∣ p * (1-X^m) * (1-X^(m+h)) - (1-X) * (1+u)) :
    coeff k (IntervalGhost.ghost p) = 1 + (-1 : ℂ)^t * k := by
  have hmh : m+h ≠ 0 := by omega
  have h0 : constantCoeff p ≠ 0 := by simp [hp]
  have h1 : constantCoeff (1-X^m : Series) ≠ 0 := by simp [hm]
  have h2 : constantCoeff (1-X^(m+h) : Series) ≠ 0 := by simp [zero_pow hmh]
  have h3 : constantCoeff (1-X : Series) ≠ 0 := by simp
  have h4 : constantCoeff (1+u) ≠ 0 := by simp [hu]
  have hl : constantCoeff (p*(1-X^m)) ≠ 0 := by simpa using mul_ne_zero h0 h1
  have hh := X_pow_dvd_iff.mp (IntervalGhost.ghost_congr
    (by simpa only [map_mul] using mul_ne_zero hl h2)
    (by simpa only [map_mul] using mul_ne_zero h3 h4) hd) k hkT
  rw [IntervalGhost.ghost_mul _ _ hl h2, IntervalGhost.ghost_mul _ _ h0 h1,
    IntervalGhost.ghost_mul _ _ h3 h4, map_sub, map_add, map_add, map_add,
    geometric_ghost m hm k hk, geometric_ghost (m+h) hmh k hk,
    sparse_ghost u hu t k ht hc htk] at hh
  have hone := geometric_ghost 1 Nat.one_ne_zero k hk
  simp only [pow_one, one_dvd, if_true, Nat.cast_one] at hone
  simpa [hmk, hmhk, hone, sub_eq_zero] using hh

end IntervalLog
