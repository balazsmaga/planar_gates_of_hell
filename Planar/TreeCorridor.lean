import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Local splitting budgets imply a global ordered-prefixSum bound

`ScalarTree` stores the errors at the leaves of an ordered binary tree.
Its internal error is the sum of its leaf errors. `Good` is a genuinely
local assumption: at each split the sum of the absolute child errors
exceeds the absolute parent error by at most one.

The main theorem proves a bound for every ordered prefixSum, and a zero
root error yields the half-height estimate. No quantile construction or
matrix-existence conclusion is assumed here.
-/

noncomputable section

namespace Planar

/-- A finite ordered binary tree with a real error at every leaf. -/
inductive ScalarTree where
  | leaf : ℝ → ScalarTree
  | branch : ScalarTree → ScalarTree → ScalarTree

namespace ScalarTree

/-- The error of an entire subtree. -/
def total : ScalarTree → ℝ
  | .leaf x => x
  | .branch l r => total l + total r

/-- Number of leaves, in left-to-right order. -/
def size : ScalarTree → ℕ
  | .leaf _ => 1
  | .branch l r => size l + size r

/-- Maximum number of edges on a root-to-leaf path. -/
def height : ScalarTree → ℕ
  | .leaf _ => 0
  | .branch l r => max (height l) (height r) + 1

/-- Leaf errors in left-to-right order. -/
def leafValues : ScalarTree → List ℝ
  | .leaf x => [x]
  | .branch l r => leafValues l ++ leafValues r

/-- Sum of the first `k` leaf errors, saturating at the full subtree. -/
def prefixSum : ScalarTree → ℕ → ℝ
  | .leaf x, k => if k = 0 then 0 else x
  | .branch l r, k =>
      if k ≤ size l then prefixSum l k else total l + prefixSum r (k - size l)

/-- The local variation budget obtained from quantile transport and rounding. -/
def Good : ScalarTree → Prop
  | .leaf _ => True
  | .branch l r =>
      Good l ∧ Good r ∧ |total l| + |total r| ≤ |total l + total r| + 1

@[simp] theorem size_pos (t : ScalarTree) : 0 < t.size := by
  induction t with
  | leaf x => simp [size]
  | branch l r ihl ihr => simp only [size]; omega

@[simp] theorem sum_leafValues (t : ScalarTree) : t.leafValues.sum = t.total := by
  induction t with
  | leaf x => simp [leafValues, total]
  | branch l r ihl ihr => simp [leafValues, total, ihl, ihr]

@[simp] theorem length_leafValues (t : ScalarTree) : t.leafValues.length = t.size := by
  induction t with
  | leaf x => simp [leafValues, size]
  | branch l r ihl ihr => simp [leafValues, size, ihl, ihr]

@[simp] theorem prefix_zero (t : ScalarTree) : t.prefixSum 0 = 0 := by
  induction t with
  | leaf x => simp [prefixSum]
  | branch l r ihl ihr => simp [prefixSum, ihl]

/-- A prefixSum containing all leaves has the total subtree error. -/
theorem prefix_eq_total_of_size_le (t : ScalarTree) :
    ∀ k, t.size ≤ k → t.prefixSum k = t.total := by
  induction t with
  | leaf x =>
      intro k hk
      have hk0 : k ≠ 0 := by simp only [size] at hk; omega
      simp [prefixSum, total, hk0]
  | branch l r ihl ihr =>
      intro k hk
      have hr : 0 < r.size := size_pos r
      have hk' : ¬ k ≤ l.size := by simp only [size] at hk; omega
      have hrk : r.size ≤ k - l.size := by simp only [size] at hk; omega
      simp only [prefixSum, if_neg hk', total]
      rw [ihr (k - l.size) hrk]

/-- The recursive prefixSum is exactly the sum of the corresponding list prefixSum. -/
theorem prefix_eq_sum_take (t : ScalarTree) :
    ∀ k, t.prefixSum k = (t.leafValues.take k).sum := by
  induction t with
  | leaf x =>
      intro k
      cases k with
      | zero => simp [prefixSum, leafValues]
      | succ k => simp [prefixSum, leafValues]
  | branch l r ihl ihr =>
      intro k
      rw [leafValues, List.take_append_eq_append_take, List.sum_append]
      rw [← ihl k, ← ihr (k - l.leafValues.length)]
      rw [length_leafValues]
      by_cases hk : k ≤ l.size
      · simp [prefixSum, hk, Nat.sub_eq_zero_of_le hk]
      · have hfull : l.prefixSum k = l.total :=
          prefix_eq_total_of_size_le l k (Nat.le_of_lt (Nat.lt_of_not_ge hk))
        simp [prefixSum, hk, hfull]

/-- A local split inequality remains valid after replacing the left child
by any of its prefixes. -/
theorem left_prefix_budget {a b p h : ℝ}
    (hchild : |p| + |a - p| ≤ |a| + h)
    (hsplit : |a| + |b| ≤ |a + b| + 1) :
    |p| + |a + b - p| ≤ |a + b| + h + 1 := by
  have htriangle : |a + b - p| ≤ |a - p| + |b| := by
    have hrearrange : a + b - p = (a - p) + b := by linarith
    rw [hrearrange]
    exact abs_add (a - p) b
  linarith

/-- The corresponding prefixSum estimate when all of the left child is included. -/
theorem right_prefix_budget {a b p h : ℝ}
    (hchild : |p| + |b - p| ≤ |b| + h)
    (hsplit : |a| + |b| ≤ |a + b| + 1) :
    |a + p| + |a + b - (a + p)| ≤ |a + b| + h + 1 := by
  have htriangle : |a + p| ≤ |a| + |p| := abs_add a p
  have hcancel : a + b - (a + p) = b - p := by linarith
  rw [hcancel]
  linarith

/-- Every prefixSum and its complementary suffix have a combined absolute
error at most the absolute root error plus tree height. -/
theorem prefix_corridor (t : ScalarTree) :
    t.Good → ∀ k,
      |t.prefixSum k| + |t.total - t.prefixSum k| ≤ |t.total| + (t.height : ℝ) := by
  induction t with
  | leaf x =>
      intro hg k
      by_cases hk : k = 0 <;> simp [prefixSum, total, height, hk]
  | branch l r ihl ihr =>
      intro hg k
      rcases hg with ⟨hgl, hgr, hsplit⟩
      by_cases hk : k ≤ l.size
      · have hstep := left_prefix_budget (ihl hgl k) hsplit
        have hheight : (l.height : ℝ) ≤ (max l.height r.height : ℕ) := by
          exact_mod_cast Nat.le_max_left l.height r.height
        simp only [prefixSum, if_pos hk, total, height, Nat.cast_add, Nat.cast_one]
        linarith
      · have hstep := right_prefix_budget (ihr hgr (k - l.size)) hsplit
        have hheight : (r.height : ℝ) ≤ (max l.height r.height : ℕ) := by
          exact_mod_cast Nat.le_max_right l.height r.height
        simp only [prefixSum, if_neg hk, total, height, Nat.cast_add, Nat.cast_one]
        linarith

/-- If the root error is zero, every ordered prefixSum has error at most
one half of the tree height. -/
theorem prefix_abs_le_half_height (t : ScalarTree) (hg : t.Good)
    (htotal : t.total = 0) (k : ℕ) :
    |t.prefixSum k| ≤ (t.height : ℝ) / 2 := by
  have h := prefix_corridor t hg k
  rw [htotal] at h
  simp only [abs_zero, zero_add, zero_sub, abs_neg] at h
  linarith

/-- List form of the same bound, useful when connecting leaves to matrix rows. -/
theorem sum_take_abs_le_half_height (t : ScalarTree) (hg : t.Good)
    (htotal : t.total = 0) (k : ℕ) :
    |(t.leafValues.take k).sum| ≤ (t.height : ℝ) / 2 := by
  rw [← prefix_eq_sum_take]
  exact prefix_abs_le_half_height t hg htotal k

/-- An explicit upper bound on the tree height may replace its exact height. -/
theorem sum_take_abs_le_half_of_height_le (t : ScalarTree) (hg : t.Good)
    (htotal : t.total = 0) {H : ℕ} (hheight : t.height ≤ H) (k : ℕ) :
    |(t.leafValues.take k).sum| ≤ (H : ℝ) / 2 := by
  have h := sum_take_abs_le_half_height t hg htotal k
  have hcast : (t.height : ℝ) ≤ (H : ℝ) := by exact_mod_cast hheight
  linarith

end ScalarTree

/-- A list-level corridor property, convenient for constructions that return
ordered lists of row errors rather than an explicit scalar tree. -/
def ListPrefixBudget (xs : List ℝ) (H : ℕ) : Prop :=
  ∀ k, |(xs.take k).sum| + |xs.sum - (xs.take k).sum| ≤ |xs.sum| + (H : ℝ)

theorem listPrefixBudget_nil : ListPrefixBudget [] 0 := by
  intro k
  simp

theorem listPrefixBudget_singleton (x : ℝ) : ListPrefixBudget [x] 0 := by
  intro k
  cases k with
  | zero => simp
  | succ k => simp

/-- Raising the available budget preserves the list-level invariant. -/
theorem ListPrefixBudget.mono {xs : List ℝ} {h H : ℕ}
    (hx : ListPrefixBudget xs h) (hbound : h ≤ H) : ListPrefixBudget xs H := by
  intro k
  have hprefix := hx k
  have hcast : (h : ℝ) ≤ (H : ℝ) := by exact_mod_cast hbound
  linarith

/-- Merge two ordered lists using only their local prefixSum budgets and the
parent/child variation inequality. -/
theorem listPrefixBudget_append {xs ys : List ℝ} {H : ℕ}
    (hx : ListPrefixBudget xs H) (hy : ListPrefixBudget ys H)
    (hsplit : |xs.sum| + |ys.sum| ≤ |xs.sum + ys.sum| + 1) :
    ListPrefixBudget (xs ++ ys) (H + 1) := by
  intro k
  by_cases hk : k ≤ xs.length
  · have hstep := ScalarTree.left_prefix_budget (hx k) hsplit
    simpa only [List.sum_append, List.take_append_of_le_length hk,
      Nat.cast_add, Nat.cast_one, add_assoc] using hstep
  · have hle : xs.length ≤ k := Nat.le_of_lt (Nat.lt_of_not_ge hk)
    have hstep := ScalarTree.right_prefix_budget (hy (k - xs.length)) hsplit
    simpa only [List.take_append_eq_append_take, List.take_of_length_le hle,
      List.sum_append, Nat.cast_add, Nat.cast_one, add_assoc] using hstep

/-- The same merge operation permits different child heights. -/
theorem listPrefixBudget_append_max {xs ys : List ℝ} {hL hR : ℕ}
    (hx : ListPrefixBudget xs hL) (hy : ListPrefixBudget ys hR)
    (hsplit : |xs.sum| + |ys.sum| ≤ |xs.sum + ys.sum| + 1) :
    ListPrefixBudget (xs ++ ys) (max hL hR + 1) := by
  exact listPrefixBudget_append (hx.mono (Nat.le_max_left _ _))
    (hy.mono (Nat.le_max_right _ _)) hsplit

/-- A zero total error turns the corridor invariant into the half-budget
bound for every prefixSum of the list. -/
theorem sum_take_abs_le_half_of_listPrefixBudget {xs : List ℝ} {H : ℕ}
    (hx : ListPrefixBudget xs H) (htotal : xs.sum = 0) (k : ℕ) :
    |(xs.take k).sum| ≤ (H : ℝ) / 2 := by
  have h := hx k
  rw [htotal] at h
  simp only [abs_zero, zero_add, zero_sub, abs_neg] at h
  linarith

end Planar
