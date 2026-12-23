import IntervalMain
import IntervalOddRoots
import IntervalWidthOne
import IntervalEvenWidthTwo

/-! Root-of-unity classification for the numerator of the original membership series,
including redundant interval generators and the full additive monoid. -/

namespace IntervalAllWidths

open IntervalMembership IntervalOriginal

def AllRootsOfUnity (p : Polynomial ℂ) : Prop :=
  ∀ z : ℂ, p.IsRoot z → ∃ n : ℕ, 0 < n ∧ z ^ n = 1

private theorem unit_norm {p : Polynomial ℂ} (hu : AllRootsOfUnity p) {z : ℂ}
    (hz : p.IsRoot z) : ‖z‖ = 1 := by
  obtain ⟨n, hn, heq⟩ := hu z hz
  exact Complex.norm_eq_one_of_pow_eq_one heq (Nat.ne_of_gt hn)

private theorem effective_classification (m H : ℕ) (hm : 2 ≤ m) (hl : 0 < H) (hh : H < m) :
    ∃ p : Polynomial ℂ, (p : PowerSeries ℂ) = (1 - PowerSeries.X) * memberSeries m H ∧
      (AllRootsOfUnity p ↔ H = 1 ∨ (H = 2 ∧ m % 2 = 0)) := by
  by_cases h₁ : H = 1
  · subst H
    refine ⟨P m 1, IntervalWidthOne.numerator_eq (by omega), ?_⟩
    constructor
    · exact fun _ ↦ Or.inl rfl
    · intro _ z hz
      exact ⟨m * (m+1), by positivity, IntervalWidthOne.root_pow_eq_one (by omega) hz⟩
  by_cases h₂ : H = 2
  · subst H
    by_cases he : m % 2 = 0
    · obtain ⟨a, ha, hma⟩ : ∃ a : ℕ, 0<a ∧ m=2*a := ⟨m/2, by omega, by omega⟩
      subst m
      refine ⟨P (2*a) 2, IntervalEvenWidthTwo.numerator_eq ha, ?_⟩
      exact ⟨fun _ ↦ Or.inr ⟨rfl, he⟩, fun _ z hz ↦ IntervalEvenWidthTwo.root_of_unity ha hz⟩
    · obtain ⟨a, ha, hma⟩ : ∃ a : ℕ, 0<a ∧ m=2*a+1 := ⟨m/2, by omega, by omega⟩
      subst m
      obtain ⟨p, hp, z, hz, hout⟩ := IntervalClassification.odd_width_two_off_circle a ha
      exact ⟨p, hp, ⟨fun hu ↦ (hout (unit_norm hu hz)).elim, by omega⟩⟩
  have hthree : 3 ≤ H := by omega
  obtain ⟨⟨z, hz, hinside⟩, _⟩ := IntervalMain.both_sides m H hthree hh
  refine ⟨P m H, P_eq_one_sub_X_mul_memberSeries hthree hh, ?_⟩
  exact ⟨fun hu ↦ (ne_of_lt hinside (unit_norm hu hz)).elim, by omega⟩

/-- The classification of the original polynomial for all positive parameters.
The power series equality uniquely specifies the polynomial by its coefficients. -/
theorem classification (m h : ℕ) (hm : 0 < m) (hh : 0 < h) :
    ∃! p : Polynomial ℂ,
      (p : PowerSeries ℂ) = (1 - PowerSeries.X) * memberSeries m h ∧
      (AllRootsOfUnity p ↔ m = 1 ∨ min h (m-1) = 1 ∨
        (min h (m-1) = 2 ∧ m % 2 = 0)) := by
  have huniq (p q : Polynomial ℂ)
      (hp : (p : PowerSeries ℂ) = (1 - PowerSeries.X) * memberSeries m h)
      (hq : (q : PowerSeries ℂ) = (1 - PowerSeries.X) * memberSeries m h) : p = q :=
    Polynomial.coe_injective ℂ (hp.trans hq.symm)
  by_cases h₁ : m = 1
  · subst m
    have hnum : ((1 : Polynomial ℂ) : PowerSeries ℂ) = (1-PowerSeries.X)*memberSeries 1 h := by
      simp [IntervalClassification.numerator_one]
    refine ⟨1, ⟨hnum, ?_⟩, fun q hq ↦ huniq q _ hq.1 hnum⟩
    constructor
    · exact fun _ ↦ Or.inl rfl
    · intro _ z hz
      simp [Polynomial.IsRoot.def] at hz
  obtain ⟨p, hp, hc⟩ := effective_classification m (min h (m-1)) (by omega) (by omega) (by omega)
  have hnum : (p : PowerSeries ℂ) = (1 - PowerSeries.X) * memberSeries m h := by
    rw [IntervalClassification.memberSeries_min hm]
    exact hp
  exact ⟨p, ⟨hnum, by simpa [h₁] using hc⟩, fun q hq ↦ huniq q p hq.1 hnum⟩

end IntervalAllWidths
