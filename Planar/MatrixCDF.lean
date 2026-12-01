import Planar.QuantileSplit
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Cumulative rows of a doubly stochastic matrix -/

noncomputable section

namespace Planar

open scoped BigOperators

/-- The cumulative mass of a matrix row to the left of a column cut. -/
def matrixRowCDF {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i : Fin n) (j : Fin (n + 1)) : ℝ :=
  ∑ k : Fin n with k.val < j.val, A i k

/-- The mass in an anchored rectangle of matrix entries. -/
def matrixPrefix {n : ℕ} (A : Fin n → Fin n → ℝ)
    (i j : Fin (n + 1)) : ℝ :=
  ∑ k : Fin n with k.val < i.val, matrixRowCDF A k j

/-- The point count in an anchored rectangle of a permutation diagram. -/
def permutationPrefix {n : ℕ} (π : Equiv.Perm (Fin n))
    (i j : Fin (n + 1)) : ℝ :=
  ∑ k : Fin n with k.val < i.val,
    if (π k).val < j.val then (1 : ℝ) else 0

theorem matrixRowCDF_zero {n : ℕ} (A : Fin n → Fin n → ℝ) (i : Fin n) :
    matrixRowCDF A i 0 = 0 := by
  simp [matrixRowCDF]

theorem matrixRowCDF_last {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hrow : ∀ i, ∑ k, A i k = 1) (i : Fin n) :
    matrixRowCDF A i (Fin.last n) = 1 := by
  simpa [matrixRowCDF] using hrow i

theorem matrixRowCDF_mono {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hnonneg : ∀ i k, 0 ≤ A i k) (i : Fin n) :
    Monotone (matrixRowCDF A i) := by
  intro j l hjl
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact lt_of_lt_of_le hk hjl
  · intro k _ _
    exact hnonneg i k

theorem sum_const_one_below_cut {n : ℕ} (j : Fin (n + 1)) :
    (∑ k : Fin n with k.val < j.val, (1 : ℝ)) = (j.val : ℝ) := by
  rw [← List.sum_take_ofFn]
  have hj : j.val ≤ n := Nat.lt_succ_iff.mp j.isLt
  simp [List.ofFn_const, List.take_replicate, min_eq_left hj]

theorem matrixRowCDF_sum {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hcol : ∀ k, ∑ i, A i k = 1) (j : Fin (n + 1)) :
    (∑ i, matrixRowCDF A i j) = (j.val : ℝ) := by
  unfold matrixRowCDF
  rw [Finset.sum_comm]
  simp_rw [hcol]
  exact sum_const_one_below_cut j

theorem matrixRowCDF_list_sum {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hcol : ∀ k, ∑ i, A i k = 1) (j : Fin (n + 1)) :
    ((List.ofFn (matrixRowCDF A)).map (fun f => f j)).sum = (j.val : ℝ) := by
  rw [List.map_ofFn, List.sum_ofFn]
  exact matrixRowCDF_sum A hcol j

theorem list_error_take_as_prefix {n : ℕ} (A : Fin n → Fin n → ℝ)
    (π : Equiv.Perm (Fin n)) (i j : Fin (n + 1)) :
    ((List.ofFn (fun k : Fin n =>
      (if (π k).val < j.val then (1 : ℝ) else 0) - matrixRowCDF A k j)).take i.val).sum =
      permutationPrefix π i j - matrixPrefix A i j := by
  rw [List.sum_take_ofFn, Finset.sum_sub_distrib]
  rfl

end Planar
