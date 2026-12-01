import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Extracting a permutation from unit-mass integer cumulative functions

The hypotheses describe actual monotone natural-valued cumulative functions,
not an assumed permutation. A row with endpoints zero and one has a single
jump. The prescribed aggregate cumulative count forces these jumps to occupy
each column exactly once.
-/

namespace Planar

open scoped BigOperators

/-- A monotone natural-valued cumulative function with endpoints zero and one
is the indicator of a unique cut after one of the `n` column positions. -/
theorem unit_cdf_has_jump {n : ℕ} (f : Fin (n + 1) → ℕ)
    (hmono : Monotone f) (hzero : f 0 = 0) (hlast : f (Fin.last n) = 1) :
    ∃ c : Fin n, ∀ j : Fin (n + 1), f j = if c.val < j.val then 1 else 0 := by
  classical
  let zeros : Finset (Fin (n + 1)) := Finset.univ.filter (fun j => f j = 0)
  have hnonempty : zeros.Nonempty := by
    refine ⟨0, ?_⟩
    simp [zeros, hzero]
  let z : Fin (n + 1) := zeros.max' hnonempty
  have hzmem : z ∈ zeros := Finset.max'_mem zeros hnonempty
  have hz : f z = 0 := (Finset.mem_filter.mp hzmem).2
  have hzneq : z ≠ Fin.last n := by
    intro heq
    rw [heq, hlast] at hz
    omega
  have hzval : z.val < n := by
    have hle : z.val ≤ n := z.le_last
    have hne : z.val ≠ n := by
      intro heq
      apply hzneq
      apply Fin.ext
      simpa using heq
    omega
  let c : Fin n := ⟨z.val, hzval⟩
  refine ⟨c, ?_⟩
  intro j
  have hupper : f j ≤ 1 := by
    simpa [hlast] using hmono (Fin.le_last j)
  by_cases hj : c.val < j.val
  · rw [if_pos hj]
    have hnotzero : f j ≠ 0 := by
      intro hjzero
      have hjmem : j ∈ zeros := by simp [zeros, hjzero]
      have hjle : j ≤ z := Finset.le_max' zeros j hjmem
      change j.val ≤ z.val at hjle
      change z.val < j.val at hj
      omega
    omega
  · rw [if_neg hj]
    have hjle : j ≤ z := by
      change j.val ≤ z.val
      change ¬ z.val < j.val at hj
      omega
    have hle : f j ≤ 0 := by simpa [hz] using hmono hjle
    omega

/-- Monotone integer CDF rows with unit endpoints and aggregate count `j`
are exactly the prefix rows of a permutation matrix. -/
theorem permutation_of_unit_cdfs {n : ℕ}
    (f : Fin n → Fin (n + 1) → ℕ)
    (hmono : ∀ i, Monotone (f i))
    (hzero : ∀ i, f i 0 = 0)
    (hlast : ∀ i, f i (Fin.last n) = 1)
    (haggregate : ∀ j : Fin (n + 1), (∑ i : Fin n, f i j) = j.val) :
    ∃ π : Equiv.Perm (Fin n), ∀ (i : Fin n) (j : Fin (n + 1)),
      f i j = if (π i).val < j.val then 1 else 0 := by
  classical
  have hexists : ∀ i : Fin n, ∃ c : Fin n,
      ∀ j : Fin (n + 1), f i j = if c.val < j.val then 1 else 0 := by
    intro i
    exact unit_cdf_has_jump (f i) (hmono i) (hzero i) (hlast i)
  let c : Fin n → Fin n := fun i => Classical.choose (hexists i)
  have hc : ∀ (i : Fin n) (j : Fin (n + 1)),
      f i j = if (c i).val < j.val then 1 else 0 := by
    intro i j
    exact Classical.choose_spec (hexists i) j
  have hsurj : Function.Surjective c := by
    intro column
    by_contra hmissing
    have hne : ∀ i : Fin n, c i ≠ column := by
      intro i heq
      exact hmissing ⟨i, heq⟩
    have hsame : ∀ i : Fin n, f i column.succ = f i column.castSucc := by
      intro i
      rw [hc i column.succ, hc i column.castSucc]
      have hneval : (c i).val ≠ column.val := by
        intro heq
        exact hne i (Fin.ext heq)
      have hcuts : ((c i).val < column.succ.val) ↔
          ((c i).val < column.castSucc.val) := by
        simp only [Fin.val_succ, Fin.coe_castSucc]
        omega
      simp only [hcuts]
    have hsum : (∑ i : Fin n, f i column.succ) =
        ∑ i : Fin n, f i column.castSucc := by
      apply Finset.sum_congr rfl
      intro i hi
      exact hsame i
    rw [haggregate column.succ, haggregate column.castSucc] at hsum
    simp only [Fin.val_succ, Fin.coe_castSucc] at hsum
    omega
  let π : Equiv.Perm (Fin n) :=
    Equiv.ofBijective c (Finite.surjective_iff_bijective.mp hsurj)
  refine ⟨π, ?_⟩
  intro i j
  exact hc i j

end Planar
