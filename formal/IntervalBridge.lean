import IntervalAllWidths

/-! A direct interface for the entire generating interval, including redundant generators. -/

namespace IntervalBridge

open scoped Classical
open IntervalOriginal IntervalMembership IntervalAllWidths

/-- Membership of the actual additive submonoid, before any width reduction. -/
noncomputable def series (m h : ℕ) : PowerSeries ℂ :=
  PowerSeries.mk fun n ↦ if n ∈ AddSubmonoid.closure (Set.Icc m (m+h)) then 1 else 0

theorem series_eq (m h : ℕ) : series m h = memberSeries m h := by
  ext n
  simp [series, member_iff_mem_closure_Icc]

/-- The unique numerator and the classification for *any* polynomial with that series. -/
theorem all_widths (m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    (∃! p : Polynomial ℂ, (p : PowerSeries ℂ) = (1 - PowerSeries.X) * series m h) ∧
    ∀ p : Polynomial ℂ, (p : PowerSeries ℂ) = (1 - PowerSeries.X) * series m h →
      ((∀ z : ℂ, p.IsRoot z → ∃ n : ℕ, 0 < n ∧ z ^ n = 1) ↔
        m = 1 ∨ min h (m-1) = 1 ∨ (min h (m-1) = 2 ∧ m % 2 = 0)) := by
  rw [series_eq]
  obtain ⟨p, ⟨hp, hc⟩, _⟩ := classification m h hm hh
  have unique (q : Polynomial ℂ)
      (hq : (q : PowerSeries ℂ) = (1 - PowerSeries.X) * memberSeries m h) : q = p :=
    Polynomial.coe_injective ℂ (hq.trans hp.symm)
  exact ⟨⟨p, hp, unique⟩, fun q hq ↦ (unique q hq).symm ▸ hc⟩

/-- The high-width witness transfers to the unreduced input even for h ≥ m. -/
theorem high_width (m h : ℕ) (hH : 3 ≤ min h (m-1)) (p : Polynomial ℂ)
    (hp : (p : PowerSeries ℂ) = (1 - PowerSeries.X) * series m h) :
    let t := (m-2) / min h (m-1) + 1
    let k := t * (m+1) + 1
    p.Monic ∧ p.coeff 0 = 1 ∧ p.natDegree = t * m ∧
      (p.roots.map (fun a ↦ a⁻¹ ^ k)).sum = 1 + (-1 : ℂ)^t * k ∧
      (∃ a, p.IsRoot a ∧ ‖a‖ < 1) ∧ (∃ b, p.IsRoot b ∧ 1 < ‖b‖) := by
  have hlt : min h (m-1) < m := by omega
  rw [series_eq, IntervalClassification.memberSeries_min (by omega : 0 < m),
    ← P_eq_one_sub_X_mul_memberSeries hH hlt] at hp
  have heq : p = P m (min h (m-1)) := Polynomial.coe_injective ℂ hp
  subst p
  exact ⟨monic_P hH hlt, coeff_P_zero (by omega), natDegree_P hH hlt,
    IntervalConclusion.power_sum m _ hH hlt, IntervalMain.both_sides m _ hH hlt⟩

end IntervalBridge
