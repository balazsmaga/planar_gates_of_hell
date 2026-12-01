import Planar.CumulativeRounding
import Planar.MatrixCDF
import Planar.PermutationExtraction
import Planar.ListMatrixBridge
import Mathlib.Data.Nat.Log

/-!
# Quantitative rounding of doubly stochastic matrices

This file connects the recursive cumulative-distribution construction to an
actual permutation.  Every matrix entry is an arbitrary real number subject
only to nonnegativity and the doubly stochastic row and column equations.
-/

noncomputable section

namespace Planar

open scoped BigOperators

/-- Every doubly stochastic matrix admits a permutation with anchored-prefix
error at most one half of any integer `H` satisfying `n ≤ 2^H`. -/
theorem doublyStochastic_rounding {n H : ℕ} (A : Fin n → Fin n → ℝ)
    (hnonneg : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = 1)
    (hcol : ∀ j, ∑ i, A i j = 1)
    (hsize : n ≤ 2 ^ H) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j : Fin (n + 1),
      |permutationPrefix π i j - matrixPrefix A i j| ≤ (H : ℝ) / 2 := by
  let fs : List (RealCDF n) := List.ofFn (matrixRowCDF A)
  have hf : ∀ f ∈ fs, IsUnitCDF f := by
    intro f hmem
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hmem
    exact ⟨matrixRowCDF_mono A hnonneg k, matrixRowCDF_zero A k,
      matrixRowCDF_last A hrow k⟩
  have hlen : fs.length ≤ 2 ^ H := by simpa [fs] using hsize
  let b : NatCDF n := fun j => j.val
  have hb : IsNatCDF b fs.length := by
    refine ⟨?_, rfl, ?_⟩
    · intro i j hij
      exact hij
    · simp [b, fs]
  obtain ⟨zs, hzmap, hzunit, hzsum, hzbudget⟩ :=
    cumulative_rounding n H fs hf hlen b hb
  obtain ⟨g, hzg⟩ := exists_ofFn_pairs zs (matrixRowCDF A) hzmap
  have hgunit (k : Fin n) : IsNatCDF (g k) 1 := by
    apply hzunit (matrixRowCDF A k, g k)
    rw [hzg]
    exact List.mem_ofFn.mpr ⟨k, rfl⟩
  have hgsum (j : Fin (n + 1)) : (∑ k : Fin n, g k j) = j.val := by
    have hs := hzsum j
    simpa [hzg, natCDFSum, List.map_ofFn, List.sum_ofFn, b] using hs
  obtain ⟨π, hπ⟩ := permutation_of_unit_cdfs g
    (fun k => (hgunit k).1) (fun k => (hgunit k).2.1)
    (fun k => (hgunit k).2.2) hgsum
  refine ⟨π, ?_⟩
  intro i j
  have htotal : (rowErrors zs j).sum = 0 := by
    rw [rowErrors_sum, hzmap, hzsum]
    change (j.val : ℝ) -
      ((List.ofFn (matrixRowCDF A)).map (fun f => f j)).sum = 0
    rw [matrixRowCDF_list_sum A hcol j]
    exact sub_self _
  have herror := sum_take_abs_le_half_of_listPrefixBudget (hzbudget j) htotal i.val
  have hlist : rowErrors zs j = List.ofFn (fun k : Fin n =>
      (if (π k).val < j.val then (1 : ℝ) else 0) - matrixRowCDF A k j) := by
    rw [hzg]
    simp only [rowErrors, List.map_ofFn]
    congr 1
    funext k
    change (g k j : ℝ) - matrixRowCDF A k j =
      (if (π k).val < j.val then (1 : ℝ) else 0) - matrixRowCDF A k j
    rw [hπ k j]
    split_ifs <;> norm_num
  rw [hlist, list_error_take_as_prefix A π i j] at herror
  exact herror

/-- The half-ceiling-logarithm bound, without an externally supplied height. -/
theorem doublyStochastic_rounding_clog {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hnonneg : ∀ i j, 0 ≤ A i j)
    (hrow : ∀ i, ∑ j, A i j = 1)
    (hcol : ∀ j, ∑ i, A i j = 1) :
    ∃ π : Equiv.Perm (Fin n), ∀ i j : Fin (n + 1),
      |permutationPrefix π i j - matrixPrefix A i j| ≤
        (Nat.clog 2 n : ℝ) / 2 := by
  exact doublyStochastic_rounding A hnonneg hrow hcol
    (Nat.le_pow_clog (by norm_num : 1 < (2 : ℕ)) n)

end Planar
