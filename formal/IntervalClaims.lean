import IntervalBridge

open IntervalBridge

namespace IntervalClaims

def all_widths : Prop :=
  ∀ (m h : ℕ) (_hm : 0 < m) (_hh : 0 < h),
    (∃! p : Polynomial ℂ, (p : PowerSeries ℂ) = (1 - PowerSeries.X) * series m h) ∧
    ∀ p : Polynomial ℂ, (p : PowerSeries ℂ) = (1 - PowerSeries.X) * series m h →
      ((∀ z : ℂ, p.IsRoot z → ∃ n : ℕ, 0 < n ∧ z ^ n = 1) ↔
        m = 1 ∨ min h (m-1) = 1 ∨ (min h (m-1) = 2 ∧ m % 2 = 0))

def high_width : Prop :=
  ∀ (m h : ℕ) (_hH : 3 ≤ min h (m-1)) (p : Polynomial ℂ)
    (_hp : (p : PowerSeries ℂ) = (1 - PowerSeries.X) * series m h),
    let t := (m-2) / min h (m-1) + 1
    let k := t * (m+1) + 1
    p.Monic ∧ p.coeff 0 = 1 ∧ p.natDegree = t * m ∧
      (p.roots.map (fun a ↦ a⁻¹ ^ k)).sum = 1 + (-1 : ℂ)^t * k ∧
      (∃ a, p.IsRoot a ∧ ‖a‖ < 1) ∧ (∃ b, p.IsRoot b ∧ 1 < ‖b‖)

end IntervalClaims

example : IntervalClaims.all_widths := IntervalBridge.all_widths
example : IntervalClaims.high_width := IntervalBridge.high_width
