import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset

namespace IntervalModuli

open Polynomial

private theorem prod_norm_roots (P : Polynomial ℂ) (hmonic : P.Monic)
    (hconst : P.coeff 0 = 1) : (P.roots.map norm).prod = 1 := by
  have hcoeff := congrArg norm ((IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hmonic)
  refine (map_multiset_prod (normHom : ℂ →*₀ ℝ) P.roots).symm.trans ?_
  simpa [hconst] using hcoeff.symm

private theorem outside_of_inside (P : Polynomial ℂ) (hmonic : P.Monic)
    (hconst : P.coeff 0 = 1) {a : ℂ} (ha : P.IsRoot a) (ha_lt : ‖a‖ < 1) :
    ∃ b, P.IsRoot b ∧ 1 < ‖b‖ := by
  classical
  by_contra! hout
  have hrest : ((P.roots.erase a).map norm).prod ≤ 1 := by
    simpa using Multiset.prod_map_le_prod_map₀ (s := P.roots.erase a) norm
      (fun _ ↦ (1 : ℝ)) (fun b _ ↦ norm_nonneg b)
      (fun b hb ↦ hout b ((mem_roots hmonic.ne_zero).mp (Multiset.mem_of_mem_erase hb)))
  have herase : ‖a‖ * ((P.roots.erase a).map norm).prod = 1 :=
    (Multiset.prod_map_erase ((mem_roots hmonic.ne_zero).mpr ha)).trans
      (prod_norm_roots P hmonic hconst)
  exact (not_lt_of_ge herase.ge) ((mul_le_of_le_one_right (norm_nonneg a) hrest).trans_lt ha_lt)

private theorem inside_of_sum (P : Polynomial ℂ) (hmonic : P.Monic) (k : ℕ)
    (hsum : (P.natDegree : ℝ) < ‖(P.roots.map (fun a ↦ a⁻¹ ^ k)).sum‖) :
    ∃ a, P.IsRoot a ∧ ‖a‖ < 1 := by
  by_contra! hin
  apply (not_le_of_gt hsum)
  have hnorm (a : ℂ) (ha : a ∈ P.roots) : ‖a⁻¹ ^ k‖ ≤ 1 := by
    rw [norm_pow, norm_inv]
    exact pow_le_one₀ (inv_nonneg.mpr (norm_nonneg a))
      (inv_le_one_of_one_le₀ (hin a ((mem_roots hmonic.ne_zero).mp ha)))
  calc
    ‖(P.roots.map (fun a ↦ a⁻¹ ^ k)).sum‖ ≤ (P.roots.map (fun a ↦ ‖a⁻¹ ^ k‖)).sum := by
      simpa only [Multiset.map_map, Function.comp_apply] using
        norm_multiset_sum_le (P.roots.map (fun a ↦ a⁻¹ ^ k))
    _ ≤ (P.natDegree : ℝ) := by
      simpa [← (IsAlgClosed.splits P).natDegree_eq_card_roots] using
        Multiset.sum_map_le_sum_map (fun a ↦ ‖a⁻¹ ^ k‖) (fun _ ↦ (1 : ℝ)) hnorm

/-- A reciprocal power sum exceeding the degree forces roots on both sides of the unit circle. -/
theorem inside_outside (P : Polynomial ℂ) (hmonic : P.Monic) (hconst : P.coeff 0 = 1)
    (k : ℕ) (hsum : (P.natDegree : ℝ) < ‖(P.roots.map (fun a ↦ a⁻¹ ^ k)).sum‖) :
    (∃ a, P.IsRoot a ∧ ‖a‖ < 1) ∧ (∃ b, P.IsRoot b ∧ 1 < ‖b‖) := by
  obtain ⟨a, ha, ha_lt⟩ := inside_of_sum P hmonic k hsum
  exact ⟨⟨a, ha, ha_lt⟩, outside_of_inside P hmonic hconst ha ha_lt⟩

end IntervalModuli
