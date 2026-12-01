import Planar.PermutonApproximation
import Planar.EndpointTransfer
import Planar.CopulaLift
import Planar.Discrepancy

/-!
# Planar equal-weight approximation for every Borel probability measure

This is the final assembly.  There is no hypothesis that the original measure
has uniform marginals, finite support, a density, or rational masses.  The
approximating nodes may coincide and need not belong to the original support.
-/

noncomputable section

open MeasureTheory Set Classical
open scoped unitInterval

namespace Planar

/-- Every Borel probability measure on the square admits `n` equal-weight
nodes with the stated endpoint-independent star bound. -/
theorem exists_equalWeight_lowerStarBound (μ : Measure Square)
    [IsProbabilityMeasure μ] {n H : ℕ} (hn : 0 < n) (hsize : n ≤ 2 ^ H) :
    ∃ z : Fin n → Square,
      LowerStarBound μ (empirical z) (((H : ℝ) / 2 + 1) / n) := by
  obtain ⟨ν, q₁, q₂, hνprob, hνmarg, hq₁, hq₂, hm₁, hm₂, hpush⟩ :=
    exists_copula_lift μ
  letI : IsProbabilityMeasure ν := hνprob
  obtain ⟨z, hz⟩ := exists_permuton_closedStarBound ν hνmarg hn hsize
  letI : IsProbabilityMeasure (empirical z) := empirical_isProbabilityMeasure hn z
  have hlower := closedStarBound_lowerStarBound hz
  have hmap := lowerStarBound_map_empirical z q₁ q₂ hq₁ hq₂ hm₁ hm₂ hlower
  rw [hpush] at hmap
  exact ⟨(Prod.map q₁ q₂) ∘ z, hmap⟩

/-- Simultaneous bounds for the actual star and rectangle suprema, attained
by the same explicit equal-weight configuration. -/
theorem planar_equal_weight_approximation (μ : Measure Square)
    [IsProbabilityMeasure μ] {n H : ℕ} (hn : 0 < n) (hsize : n ≤ 2 ^ H) :
    ∃ z : Fin n → Square,
      starError μ (empirical z) ≤ ((H : ℝ) / 2 + 1) / n ∧
      rectangleError μ (empirical z) ≤ (2 * (H : ℝ) + 4) / n := by
  obtain ⟨z, hz⟩ := exists_equalWeight_lowerStarBound μ hn hsize
  letI : IsProbabilityMeasure (empirical z) := empirical_isProbabilityMeasure hn z
  refine ⟨z, closedStarBound_starError_le (lowerStarBound_closedStarBound hz), ?_⟩
  have hrect := lowerStarBound_rectangleError_le hz
  calc
    rectangleError μ (empirical z) ≤ 4 * (((H : ℝ) / 2 + 1) / n) := hrect
    _ = (2 * (H : ℝ) + 4) / n := by ring

/-- The exact infimum/supremum quantities in the measure approximation problem. -/
theorem planar_optimal_errors_le (μ : Measure Square)
    [IsProbabilityMeasure μ] {n H : ℕ} (hn : 0 < n) (hsize : n ≤ 2 ^ H) :
    equalWeightStarError μ n ≤ ((H : ℝ) / 2 + 1) / n ∧
      equalWeightRectangleError μ n ≤ (2 * (H : ℝ) + 4) / n := by
  obtain ⟨z, hstar, hrect⟩ := planar_equal_weight_approximation μ hn hsize
  exact ⟨equalWeightStarError_le_of_witness μ hn z hstar,
    equalWeightRectangleError_le_of_witness μ hn z hrect⟩

/-- `Nat.clog 2 n` is the least integer `H` for which `n ≤ 2^H`. -/
theorem exists_equalWeight_lowerStarBound_clog (μ : Measure Square)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) :
    ∃ z : Fin n → Square,
      LowerStarBound μ (empirical z) (((Nat.clog 2 n : ℝ) / 2 + 1) / n) := by
  exact exists_equalWeight_lowerStarBound μ hn
    (Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) n)

theorem planar_equal_weight_approximation_clog (μ : Measure Square)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) :
    ∃ z : Fin n → Square,
      starError μ (empirical z) ≤ ((Nat.clog 2 n : ℝ) / 2 + 1) / n ∧
      rectangleError μ (empirical z) ≤ (2 * (Nat.clog 2 n : ℝ) + 4) / n := by
  exact planar_equal_weight_approximation μ hn
    (Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) n)

/-- The planar Gates of Hell upper bound, for the genuine equal-weight
infimum over all node configurations and the genuine rectangle supremum. -/
theorem planar_gates_of_hell_bound (μ : Measure Square)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) :
    equalWeightStarError μ n ≤ ((Nat.clog 2 n : ℝ) / 2 + 1) / n ∧
      equalWeightRectangleError μ n ≤ (2 * (Nat.clog 2 n : ℝ) + 4) / n := by
  exact planar_optimal_errors_le μ hn
    (Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) n)

end Planar
