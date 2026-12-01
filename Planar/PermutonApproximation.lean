import Planar.MeasureTransfer
import Planar.MatrixRounding
import Mathlib.Data.Real.Archimedean

/-!
# Actual equal-weight approximation of uniform-marginal Borel measures

This module applies the finite matrix theorem to the cell matrix of a measure,
constructs midpoint permutation nodes, and bounds every real-coordinate prefix.
-/

noncomputable section

open MeasureTheory Set Classical
open scoped BigOperators ENNReal unitInterval

namespace Planar

theorem matrixPrefix_eq_measureMatrixPrefix {n : ℕ}
    (A : Fin n → Fin n → ℝ) (k l : Fin (n + 1)) :
    matrixPrefix A k l = measureMatrixPrefix A k.val l.val := by
  simp only [matrixPrefix, matrixRowCDF, measureMatrixPrefix, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hik : i.val < k.val <;> simp [hik]

def midpoint {n : ℕ} (hn : 0 < n) (i : Fin n) : I :=
  ⟨((i.val : ℝ) + 1 / 2) / n, by
    have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt i.isLt
    constructor
    · exact div_nonneg (by have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg i.val; linarith) hnR.le
    · exact (div_le_one hnR).2 (by linarith)⟩

def midpointNodes {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n)) : Fin n → Square :=
  fun i => (midpoint hn i, midpoint hn (π i))

def nearestGridIndex (n : ℕ) (x : ℝ) : ℕ := ⌊(n : ℝ) * x + 1 / 2⌋₊

theorem nearestGridIndex_le (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    nearestGridIndex n x ≤ n := by
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hnonneg : 0 ≤ (n : ℝ) * x + 1 / 2 := by
    have := mul_nonneg hnR hx.1
    linarith
  have hxmul := mul_le_mul_of_nonneg_left hx.2 hnR
  have hlt : (n : ℝ) * x + 1 / 2 < ((n + 1 : ℕ) : ℝ) := by
    simp only [Nat.cast_add, Nat.cast_one]
    linarith
  exact Nat.lt_succ_iff.mp ((Nat.floor_lt hnonneg).2 hlt)

def nearestGridCut (n : ℕ) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : Fin (n + 1) :=
  ⟨nearestGridIndex n x, Nat.lt_succ_iff.mpr (nearestGridIndex_le n hx)⟩

theorem midpoint_le_iff {n : ℕ} (hn : 0 < n) (i : Fin n)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (midpoint hn i : ℝ) ≤ x ↔ i.val < nearestGridIndex n x := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) * x + 1 / 2 := by
    have := mul_nonneg hnR.le hx.1
    linarith
  change ((i.val : ℝ) + 1 / 2) / n ≤ x ↔
    i.val < ⌊(n : ℝ) * x + 1 / 2⌋₊
  rw [Nat.lt_iff_add_one_le, Nat.le_floor_iff hnonneg, div_le_iff₀ hnR]
  simp only [Nat.cast_add, Nat.cast_one]
  constructor <;> intro h <;> nlinarith

theorem nearestGridIndex_dist {n : ℕ} (hn : 0 < n)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |x - (nearestGridIndex n x : ℝ) / n| ≤ (1 / 2 : ℝ) / n := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hnonneg : 0 ≤ (n : ℝ) * x + 1 / 2 := by
    have := mul_nonneg hnR.le hx.1
    linarith
  have hlow := Nat.floor_le hnonneg
  have hupp := Nat.lt_floor_add_one ((n : ℝ) * x + 1 / 2)
  have habs : |(n : ℝ) * x - (nearestGridIndex n x : ℝ)| ≤ 1 / 2 := by
    apply abs_le.mpr
    change -(1 / 2 : ℝ) ≤ (n : ℝ) * x -
      (⌊(n : ℝ) * x + 1 / 2⌋₊ : ℝ) ∧
      (n : ℝ) * x - (⌊(n : ℝ) * x + 1 / 2⌋₊ : ℝ) ≤ 1 / 2
    constructor <;> linarith
  calc
    |x - (nearestGridIndex n x : ℝ) / n| =
      |((n : ℝ) * x - (nearestGridIndex n x : ℝ)) / n| := by
        congr 1
        field_simp [hnR.ne']
        ring
    _ = |(n : ℝ) * x - (nearestGridIndex n x : ℝ)| / n := by
      rw [abs_div, abs_of_pos hnR]
    _ ≤ (1 / 2 : ℝ) / n := div_le_div_of_nonneg_right habs hnR.le

theorem midpoint_empirical_cdf {n : ℕ} (hn : 0 < n) (π : Equiv.Perm (Fin n))
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    cdf2 (empirical (midpointNodes hn π)) x y =
      permutationPrefix π (nearestGridCut n x hx) (nearestGridCut n y hy) / n := by
  rw [cdf2, empirical_real_apply _ _ (measurableSet_lowerBox x y)]
  congr 1
  simp only [permutationPrefix, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  have hxiff := midpoint_le_iff hn i hx
  have hyiff := midpoint_le_iff hn (π i) hy
  simp only [midpointNodes, lowerBox, Set.mem_setOf_eq, nearestGridCut]
  simp only [hxiff, hyiff]
  by_cases hix : i.val < nearestGridIndex n x <;> simp [hix]

theorem scaled_abs_bound {p f c n : ℝ} (hn : 0 < n) (h : |p - n * f| ≤ c) :
    |f - p / n| ≤ c / n := by
  have heq : f - p / n = -(p - n * f) / n := by field_simp; ring
  rw [heq, abs_div, abs_neg, abs_of_pos hn]
  exact div_le_div_of_nonneg_right h hn.le

/-- The grid matrix discrepancy plus the two half-cell marginal strips. -/
theorem permuton_midpoint_error (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) {n H : ℕ} (hn : 0 < n)
    (π : Equiv.Perm (Fin n))
    (hπ : ∀ i j : Fin (n + 1),
      |permutationPrefix π i j - matrixPrefix (measureCellMatrix μ n) i j| ≤ (H : ℝ) / 2)
    {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |cdf2 μ x y - cdf2 (empirical (midpointNodes hn π)) x y| ≤
      ((H : ℝ) / 2 + 1) / n := by
  let k := nearestGridCut n x hx
  let l := nearestGridCut n y hy
  have hk : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
  have hl : l.val ≤ n := Nat.lt_succ_iff.mp l.isLt
  have hk_mem := grid_coord_mem hn hk
  have hl_mem := grid_coord_mem hn hl
  have hgrid := hπ k l
  rw [matrixPrefix_eq_measureMatrixPrefix, measureCellMatrix_prefix μ hμ n hk hl] at hgrid
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hscaled := scaled_abs_bound hnR hgrid
  have hx_dist := nearestGridIndex_dist hn hx
  have hy_dist := nearestGridIndex_dist hn hy
  have hstrip := cdf2_lipschitz μ hμ hx hy hk_mem hl_mem
  have htriangle := abs_sub_le (cdf2 μ x y)
    (cdf2 μ ((k.val : ℝ) / n) ((l.val : ℝ) / n)) (permutationPrefix π k l / n)
  rw [midpoint_empirical_cdf hn π hx hy]
  change |cdf2 μ x y - permutationPrefix π k l / n| ≤ ((H : ℝ) / 2 + 1) / n
  change |x - (k.val : ℝ) / n| ≤ (1 / 2 : ℝ) / n at hx_dist
  change |y - (l.val : ℝ) / n| ≤ (1 / 2 : ℝ) / n at hy_dist
  have hhalf : (1 / 2 : ℝ) / n + (1 / 2 : ℝ) / n = (1 : ℝ) / n := by ring
  rw [add_div]
  linarith

theorem lowerBox_empty_of_left_neg {x y : ℝ} (hx : x < 0) : lowerBox x y = ∅ := by
  ext p
  have hfalse : ¬ (p.1 : ℝ) ≤ x := not_le_of_gt (hx.trans_le p.1.property.1)
  simp [lowerBox, hfalse]

theorem lowerBox_empty_of_right_neg {x y : ℝ} (hy : y < 0) : lowerBox x y = ∅ := by
  ext p
  have hfalse : ¬ (p.2 : ℝ) ≤ y := not_le_of_gt (hy.trans_le p.2.property.1)
  simp [lowerBox, hfalse]

theorem lowerBox_min_one (x y : ℝ) : lowerBox x y = lowerBox (min x 1) (min y 1) := by
  ext p
  simp [lowerBox, le_min_iff, p.1.property.2, p.2.property.2]

/-- A fully quantified Borel-measure approximation theorem for uniform marginals. -/
theorem exists_permuton_closedStarBound (μ : Measure Square) [IsProbabilityMeasure μ]
    (hμ : HasUniformMarginals μ) {n H : ℕ} (hn : 0 < n) (hsize : n ≤ 2 ^ H) :
    ∃ z : Fin n → Square, ClosedStarBound μ (empirical z) (((H : ℝ) / 2 + 1) / n) := by
  obtain ⟨π, hπ⟩ := doublyStochastic_rounding (measureCellMatrix μ n)
    (measureCellMatrix_nonneg μ n) (measureCellMatrix_row_sum μ hμ hn)
    (measureCellMatrix_col_sum μ hμ hn) hsize
  refine ⟨midpointNodes hn π, ?_⟩
  intro x y
  have hC : 0 ≤ ((H : ℝ) / 2 + 1) / n := by
    apply div_nonneg
    · have hH : (0 : ℝ) ≤ H := Nat.cast_nonneg H
      linarith
    · exact Nat.cast_nonneg n
  by_cases hx : x < 0
  · simp only [cdf2, lowerBox_empty_of_left_neg hx, measureReal_empty, sub_self, abs_zero]
    exact hC
  by_cases hy : y < 0
  · simp only [cdf2, lowerBox_empty_of_right_neg hy, measureReal_empty, sub_self, abs_zero]
    exact hC
  have hx' : min x 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_of_not_gt hx) zero_le_one, min_le_right _ _⟩
  have hy' : min y 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨le_min (le_of_not_gt hy) zero_le_one, min_le_right _ _⟩
  have h := permuton_midpoint_error μ hμ hn π hπ hx' hy'
  simpa only [cdf2, ← lowerBox_min_one] using h

theorem exists_permuton_closedStarBound_clog (μ : Measure Square)
    [IsProbabilityMeasure μ] (hμ : HasUniformMarginals μ) {n : ℕ} (hn : 0 < n) :
    ∃ z : Fin n → Square,
      ClosedStarBound μ (empirical z) (((Nat.clog 2 n : ℝ) / 2 + 1) / n) := by
  exact exists_permuton_closedStarBound μ hμ hn
    (Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) n)

end Planar
