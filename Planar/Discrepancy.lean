import Planar.MeasureTransfer

/-!
# The actual supremum and infimum discrepancy quantities

The rectangle supremum ranges over all closed axis-parallel rectangles of the
unit square; allowing reversed endpoints only adds empty rectangles.  The
infimum ranges over all `n`-tuples, including coincident nodes.
-/

noncomputable section

open MeasureTheory Set Classical
open scoped unitInterval

namespace Planar

def rectangleValue (μ ν : Measure Square) (p : Square × Square) : ℝ :=
  |μ.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2) -
    ν.real (Icc p.1.1 p.1.2 ×ˢ Icc p.2.1 p.2.2)|

def rectangleError (μ ν : Measure Square) : ℝ :=
  sSup (Set.range (rectangleValue μ ν))

def starValue (μ ν : Measure Square) (p : ℝ × ℝ) : ℝ :=
  |cdf2 μ p.1 p.2 - cdf2 ν p.1 p.2|

def starError (μ ν : Measure Square) : ℝ :=
  sSup (Set.range (starValue μ ν))

def equalWeightRectangleError (μ : Measure Square) (n : ℕ) : ℝ :=
  sInf (Set.range (fun z : Fin n → Square => rectangleError μ (empirical z)))

def equalWeightStarError (μ : Measure Square) (n : ℕ) : ℝ :=
  sInf (Set.range (fun z : Fin n → Square => starError μ (empirical z)))

theorem abs_measureReal_sub_le_one (μ ν : Measure Square)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (s : Set Square) :
    |μ.real s - ν.real s| ≤ 1 := by
  have hm₀ : 0 ≤ μ.real s := measureReal_nonneg
  have hn₀ : 0 ≤ ν.real s := measureReal_nonneg
  have hm₁ : μ.real s ≤ 1 := measureReal_le_one
  have hn₁ : ν.real s ≤ 1 := measureReal_le_one
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem rectangleError_nonneg (μ ν : Measure Square)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 0 ≤ rectangleError μ ν := by
  have hb : BddAbove (Set.range (rectangleValue μ ν)) := by
    refine ⟨1, ?_⟩
    rintro x ⟨p, rfl⟩
    exact abs_measureReal_sub_le_one μ ν _
  have hp : rectangleValue μ ν ((0, 0), (0, 0)) ∈ Set.range (rectangleValue μ ν) :=
    Set.mem_range_self _
  exact le_trans (abs_nonneg _) (le_csSup hb hp)

theorem starError_nonneg (μ ν : Measure Square)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : 0 ≤ starError μ ν := by
  have hb : BddAbove (Set.range (starValue μ ν)) := by
    refine ⟨1, ?_⟩
    rintro x ⟨p, rfl⟩
    exact abs_measureReal_sub_le_one μ ν _
  have hp : starValue μ ν (0, 0) ∈ Set.range (starValue μ ν) := Set.mem_range_self _
  exact le_trans (abs_nonneg _) (le_csSup hb hp)

theorem closedStarBound_starError_le {μ ν : Measure Square} {C : ℝ}
    (h : ClosedStarBound μ ν C) : starError μ ν ≤ C := by
  apply csSup_le (Set.range_nonempty _)
  rintro x ⟨p, rfl⟩
  exact h p.1 p.2

theorem lowerStarBound_nonneg {μ ν : Measure Square} {C : ℝ}
    (h : LowerStarBound μ ν C) : 0 ≤ C := by
  have hzero := h ∅ ∅ MeasurableSet.empty MeasurableSet.empty
    isLowerSet_empty isLowerSet_empty
  simpa using hzero

theorem lowerStarBound_rectangleError_le {μ ν : Measure Square}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ}
    (h : LowerStarBound μ ν C) : rectangleError μ ν ≤ 4 * C := by
  apply csSup_le (Set.range_nonempty _)
  rintro x ⟨p, rfl⟩
  have hC := lowerStarBound_nonneg h
  by_cases hx : p.1.1 ≤ p.1.2
  · by_cases hy : p.2.1 ≤ p.2.2
    · exact lowerStarBound_closed_rectangle h _ _ _ _ hx hy
    · have he : Icc p.2.1 p.2.2 = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hy)
      simp only [rectangleValue, he, Set.prod_empty, measureReal_empty, sub_self, abs_zero]
      linarith
  · have he : Icc p.1.1 p.1.2 = ∅ := Icc_eq_empty_of_lt (lt_of_not_ge hx)
    simp only [rectangleValue, he, Set.empty_prod, measureReal_empty, sub_self, abs_zero]
    linarith

theorem equalWeightRectangleError_le_of_witness (μ : Measure Square)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (z : Fin n → Square) {C : ℝ}
    (hz : rectangleError μ (empirical z) ≤ C) : equalWeightRectangleError μ n ≤ C := by
  have hb : BddBelow (Set.range (fun z : Fin n → Square => rectangleError μ (empirical z))) := by
    refine ⟨0, ?_⟩
    rintro x ⟨w, rfl⟩
    letI := empirical_isProbabilityMeasure hn w
    exact rectangleError_nonneg μ (empirical w)
  exact (csInf_le hb (Set.mem_range_self z)).trans hz

theorem equalWeightStarError_le_of_witness (μ : Measure Square)
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n) (z : Fin n → Square) {C : ℝ}
    (hz : starError μ (empirical z) ≤ C) : equalWeightStarError μ n ≤ C := by
  have hb : BddBelow (Set.range (fun z : Fin n → Square => starError μ (empirical z))) := by
    refine ⟨0, ?_⟩
    rintro x ⟨w, rfl⟩
    letI := empirical_isProbabilityMeasure hn w
    exact starError_nonneg μ (empirical w)
  exact (csInf_le hb (Set.mem_range_self z)).trans hz

end Planar
