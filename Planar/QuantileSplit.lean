import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Fin.Basic
import Lean.Elab.Tactic.Omega
import Lean.Elab.Tactic.NormCast

/-!
# Ordered quantile splitting

The construction in this file uses a finite minimum of directed cones.
It therefore needs no measure-theoretic integration.  All inputs and all
inequalities in the splitting theorem are quantified over the real numbers.
-/

namespace Planar

noncomputable section

/-- The directed, monotone, one-Lipschitz extension of finite cumulative data. -/
def quantilePrimitive {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (t : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun j => L j + max 0 (t - C j))

theorem quantilePrimitive_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (t : ℝ) (j : ι) :
    quantilePrimitive C L t ≤ L j + max 0 (t - C j) := by
  exact Finset.inf'_le _ (Finset.mem_univ j)

theorem le_quantilePrimitive {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (t z : ℝ)
    (h : ∀ j, z ≤ L j + max 0 (t - C j)) :
    z ≤ quantilePrimitive C L t := by
  exact Finset.le_inf' Finset.univ_nonempty _ (fun j _ => h j)

/-- A finite minimum of nondecreasing functions is nondecreasing. -/
theorem quantilePrimitive_mono {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) : Monotone (quantilePrimitive C L) := by
  intro x y hxy
  apply le_quantilePrimitive
  intro j
  calc
    quantilePrimitive C L x ≤ L j + max 0 (x - C j) :=
      quantilePrimitive_le C L x j
    _ ≤ L j + max 0 (y - C j) :=
      add_le_add_left (max_le_max_left 0 (sub_le_sub_right hxy (C j))) (L j)

/-- The directed Lipschitz estimate for a single cone. -/
theorem directedCone_increment (x y c : ℝ) (hxy : x ≤ y) :
    max 0 (y - c) ≤ max 0 (x - c) + (y - x) := by
  apply max_le
  · have h0 : 0 ≤ max 0 (x - c) := le_max_left _ _
    linarith
  · have hx : x - c ≤ max 0 (x - c) := le_max_right _ _
    linarith

/-- The finite extension is one-Lipschitz in the ordered sense. -/
theorem quantilePrimitive_increment {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (x y : ℝ) (hxy : x ≤ y) :
    0 ≤ quantilePrimitive C L y - quantilePrimitive C L x ∧
      quantilePrimitive C L y - quantilePrimitive C L x ≤ y - x := by
  constructor
  · exact sub_nonneg.mpr (quantilePrimitive_mono C L hxy)
  · have h : quantilePrimitive C L y - (y - x) ≤ quantilePrimitive C L x := by
      apply le_quantilePrimitive
      intro j
      have h₁ := quantilePrimitive_le C L y j
      have h₂ := directedCone_increment x y (C j) hxy
      linarith
    linarith

/-- The compatibility condition expresses directed one-Lipschitz data. -/
def CumulativeCompatible {ι : Type*} (C L : ι → ℝ) : Prop :=
  ∀ i j, L i ≤ L j + max 0 (C i - C j)

theorem quantilePrimitive_interpolates {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (h : CumulativeCompatible C L) (j : ι) :
    quantilePrimitive C L (C j) = L j := by
  apply le_antisymm
  · simpa using quantilePrimitive_le C L (C j) j
  · exact le_quantilePrimitive C L (C j) (L j) (h j)

/-- Ordered cumulative child masses dominated by parent increments are compatible. -/
theorem cumulativeCompatible_of_ordered {ι : Type*} [LinearOrder ι]
    (C L : ι → ℝ)
    (h : ∀ i j, i ≤ j → 0 ≤ L j - L i ∧ L j - L i ≤ C j - C i) :
    CumulativeCompatible C L := by
  intro i j
  rcases le_total i j with hij | hji
  · have h₁ := (h i j hij).1
    have h₂ : 0 ≤ max 0 (C i - C j) := le_max_left _ _
    linarith
  · have h₁ := (h j i hji).2
    have h₂ : C i - C j ≤ max 0 (C i - C j) := le_max_right _ _
    linarith

theorem cumulative_ordered_of_monotone {ι : Type*} [Preorder ι]
    (C L : ι → ℝ) (hL : Monotone L)
    (hR : Monotone (fun j => C j - L j)) :
    ∀ i j, i ≤ j → 0 ≤ L j - L i ∧ L j - L i ≤ C j - C i := by
  intro i j hij
  have h₁ := hL hij
  have h₂ := hR hij
  change C i - L i ≤ C j - L j at h₂
  constructor <;> linarith

/-- Rounding a real number to the nearest integer, with upward half-integer ties. -/
def nearestInt (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

theorem nearestInt_error_strict (x : ℝ) :
    -(1 / 2 : ℝ) < (nearestInt x : ℝ) - x ∧
      (nearestInt x : ℝ) - x ≤ 1 / 2 := by
  have h₁ := Int.floor_le (x + (1 / 2 : ℝ))
  have h₂ := Int.lt_floor_add_one (x + (1 / 2 : ℝ))
  change -(1 / 2 : ℝ) < (⌊x + (1 / 2 : ℝ)⌋ : ℝ) - x ∧
    (⌊x + (1 / 2 : ℝ)⌋ : ℝ) - x ≤ 1 / 2
  constructor <;> linarith

theorem nearestInt_error (x : ℝ) :
    -(1 / 2 : ℝ) ≤ (nearestInt x : ℝ) - x ∧
      (nearestInt x : ℝ) - x ≤ 1 / 2 := by
  exact ⟨(nearestInt_error_strict x).1.le, (nearestInt_error_strict x).2⟩

theorem nearestInt_mono : Monotone nearestInt := by
  intro x y hxy
  exact Int.floor_mono (by linarith : x + (1 / 2 : ℝ) ≤ y + 1 / 2)

@[simp] theorem nearestInt_int (z : ℤ) : nearestInt (z : ℝ) = z := by
  unfold nearestInt
  apply Int.floor_eq_iff.mpr
  constructor <;> linarith

/-- Ordered one-Lipschitz functions have nearest-integer unit increments. -/
theorem nearestInt_unit_increment (G : ℝ → ℝ)
    (hG : ∀ x y, x ≤ y → 0 ≤ G y - G x ∧ G y - G x ≤ y - x)
    (r : ℝ) :
    nearestInt (G (r + 1)) - nearestInt (G r) = 0 ∨
      nearestInt (G (r + 1)) - nearestInt (G r) = 1 := by
  have hg := hG r (r + 1) (by linarith)
  have hq₀ : nearestInt (G r) ≤ nearestInt (G (r + 1)) :=
    nearestInt_mono (by linarith)
  have he₀ := (nearestInt_error_strict (G r)).1
  have he₁ := (nearestInt_error_strict (G (r + 1))).2
  have hreal : ((nearestInt (G (r + 1)) - nearestInt (G r) : ℤ) : ℝ) < 2 := by
    push_cast
    linarith
  have hint : nearestInt (G (r + 1)) - nearestInt (G r) < 2 := by
    exact_mod_cast hreal
  omega

/-- The decisive child-error enclosure, with the parent's error retaining its sign. -/
theorem nearestInt_child_error (G : ℝ → ℝ)
    (hG : ∀ x y, x ≤ y → 0 ≤ G y - G x ∧ G y - G x ≤ y - x)
    (b c : ℝ) :
    min 0 (b - c) - 1 / 2 ≤ (nearestInt (G b) : ℝ) - G c ∧
      (nearestInt (G b) : ℝ) - G c ≤ max 0 (b - c) + 1 / 2 := by
  have he := nearestInt_error (G b)
  rcases le_total c b with hcb | hbc
  · have hg := hG c b hcb
    have hnonneg : 0 ≤ b - c := sub_nonneg.mpr hcb
    rw [min_eq_left hnonneg, max_eq_right hnonneg]
    constructor <;> linarith
  · have hg := hG b c hbc
    have hnonpos : b - c ≤ 0 := sub_nonpos.mpr hbc
    rw [min_eq_right hnonpos, max_eq_left hnonpos]
    constructor <;> linarith

/-- Cumulative integer child counts obtained from the constructed primitive. -/
def quantileCounts {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (r : ℕ) : ℤ :=
  nearestInt (quantilePrimitive C L (r : ℝ))

theorem quantileCounts_mono {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) : Monotone (quantileCounts C L) := by
  intro r s hrs
  apply nearestInt_mono
  apply quantilePrimitive_mono
  exact_mod_cast hrs

/-- Integer Lipschitz control, including counts separated by many ranks. -/
theorem quantileCounts_lipschitz {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (r s : ℕ) (hrs : r ≤ s) :
    0 ≤ quantileCounts C L s - quantileCounts C L r ∧
      quantileCounts C L s - quantileCounts C L r ≤ (s : ℤ) - (r : ℤ) := by
  have hm := quantileCounts_mono C L hrs
  have hg := quantilePrimitive_increment C L (r : ℝ) (s : ℝ)
    (by exact_mod_cast hrs)
  have he₀ := (nearestInt_error_strict (quantilePrimitive C L (r : ℝ))).1
  have he₁ := (nearestInt_error_strict (quantilePrimitive C L (s : ℝ))).2
  have hreal : ((quantileCounts C L s - quantileCounts C L r : ℤ) : ℝ) <
      ((s : ℤ) - (r : ℤ) + 1 : ℤ) := by
    push_cast
    unfold quantileCounts
    linarith
  have hint : quantileCounts C L s - quantileCounts C L r <
      (s : ℤ) - (r : ℤ) + 1 := by
    exact_mod_cast hreal
  omega

theorem quantileCounts_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (hzero : quantileCounts C L 0 = 0) (r : ℕ) :
    0 ≤ quantileCounts C L r := by
  have hm := quantileCounts_mono C L (Nat.zero_le r)
  simpa [hzero] using hm

theorem quantileCounts_increment {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (r : ℕ) :
    quantileCounts C L (r + 1) - quantileCounts C L r = 0 ∨
      quantileCounts C L (r + 1) - quantileCounts C L r = 1 := by
  simpa [quantileCounts] using
    nearestInt_unit_increment (quantilePrimitive C L)
      (quantilePrimitive_increment C L) (r : ℝ)

theorem quantileCounts_child_error {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (h : CumulativeCompatible C L) (j : ι) (r : ℕ) :
    min 0 ((r : ℝ) - C j) - 1 / 2 ≤ (quantileCounts C L r : ℝ) - L j ∧
      (quantileCounts C L r : ℝ) - L j ≤ max 0 ((r : ℝ) - C j) + 1 / 2 := by
  simpa [quantileCounts, quantilePrimitive_interpolates C L h j] using
    nearestInt_child_error (quantilePrimitive C L)
      (quantilePrimitive_increment C L) (r : ℝ) (C j)

theorem quantileCounts_at_integer {ι : Type*} [Fintype ι] [Nonempty ι]
    (C L : ι → ℝ) (h : CumulativeCompatible C L) (j : ι)
    (r : ℕ) (z : ℤ) (hC : C j = (r : ℝ)) (hL : L j = (z : ℝ)) :
    quantileCounts C L r = z := by
  unfold quantileCounts
  rw [← hC, quantilePrimitive_interpolates C L h j, hL]
  exact nearestInt_int z

/-- Fully quantified finite splitting theorem. The integer function is constructed,
not assumed; its increments are precisely the selectable zero-one decisions. -/
theorem quantile_split_exists (N m ell : ℕ) (C L : Fin (N + 1) → ℝ)
    (hC0 : C 0 = 0) (hL0 : L 0 = 0)
    (hCm : C (Fin.last N) = (m : ℝ))
    (hLell : L (Fin.last N) = (ell : ℝ))
    (hordered : ∀ i j, i ≤ j → 0 ≤ L j - L i ∧ L j - L i ≤ C j - C i) :
    ∃ q : ℕ → ℤ,
      q 0 = 0 ∧ q m = (ell : ℤ) ∧
      (∀ r, q (r + 1) - q r = 0 ∨ q (r + 1) - q r = 1) ∧
      (∀ (j : Fin (N + 1)) (r : ℕ),
        min 0 ((r : ℝ) - C j) - 1 / 2 ≤ (q r : ℝ) - L j ∧
        (q r : ℝ) - L j ≤ max 0 ((r : ℝ) - C j) + 1 / 2) := by
  have hc := cumulativeCompatible_of_ordered C L hordered
  refine ⟨quantileCounts C L, ?_, ?_, quantileCounts_increment C L,
    quantileCounts_child_error C L hc⟩
  · exact quantileCounts_at_integer C L hc 0 0 0 (by simpa using hC0)
      (by simpa using hL0)
  · exact quantileCounts_at_integer C L hc (Fin.last N) m (ell : ℤ) hCm
      (by simpa using hLell)

/-- The splitting theorem with the integer Lipschitz data needed to form both
monotone child cumulative distributions. -/
theorem quantile_split_exists_strong (N m ell : ℕ) (C L : Fin (N + 1) → ℝ)
    (hC0 : C 0 = 0) (hL0 : L 0 = 0)
    (hCm : C (Fin.last N) = (m : ℝ))
    (hLell : L (Fin.last N) = (ell : ℝ))
    (hordered : ∀ i j, i ≤ j → 0 ≤ L j - L i ∧ L j - L i ≤ C j - C i) :
    ∃ q : ℕ → ℤ,
      q 0 = 0 ∧ q m = (ell : ℤ) ∧
      Monotone q ∧
      (∀ r, 0 ≤ q r) ∧
      (∀ r s, r ≤ s → 0 ≤ q s - q r ∧ q s - q r ≤ (s : ℤ) - (r : ℤ)) ∧
      (∀ r, q (r + 1) - q r = 0 ∨ q (r + 1) - q r = 1) ∧
      (∀ (j : Fin (N + 1)) (r : ℕ),
        min 0 ((r : ℝ) - C j) - 1 / 2 ≤ (q r : ℝ) - L j ∧
        (q r : ℝ) - L j ≤ max 0 ((r : ℝ) - C j) + 1 / 2) := by
  have hc := cumulativeCompatible_of_ordered C L hordered
  have hz : quantileCounts C L 0 = 0 :=
    quantileCounts_at_integer C L hc 0 0 0 (by simpa using hC0)
      (by simpa using hL0)
  have hm : quantileCounts C L m = (ell : ℤ) :=
    quantileCounts_at_integer C L hc (Fin.last N) m (ell : ℤ) hCm
      (by simpa using hLell)
  exact ⟨quantileCounts C L, hz, hm, quantileCounts_mono C L,
    quantileCounts_nonneg C L hz, quantileCounts_lipschitz C L,
    quantileCounts_increment C L, quantileCounts_child_error C L hc⟩

/-- Natural-valued cumulative counts for recursive finite-CDF assembly. -/
theorem quantile_split_exists_nat (N m ell : ℕ) (C L : Fin (N + 1) → ℝ)
    (hC0 : C 0 = 0) (hL0 : L 0 = 0)
    (hCm : C (Fin.last N) = (m : ℝ))
    (hLell : L (Fin.last N) = (ell : ℝ))
    (hordered : ∀ i j, i ≤ j → 0 ≤ L j - L i ∧ L j - L i ≤ C j - C i) :
    ∃ q : ℕ → ℕ,
      q 0 = 0 ∧ q m = ell ∧ Monotone q ∧
      (∀ r, q r ≤ r) ∧
      (∀ r s, r ≤ s → q s - q r ≤ s - r) ∧
      (∀ (j : Fin (N + 1)) (r : ℕ),
        min 0 ((r : ℝ) - C j) - 1 / 2 ≤ (q r : ℝ) - L j ∧
        (q r : ℝ) - L j ≤ max 0 ((r : ℝ) - C j) + 1 / 2) := by
  obtain ⟨q, hq0, hqm, hmono, hnonneg, hlip, _, herr⟩ :=
    quantile_split_exists_strong N m ell C L hC0 hL0 hCm hLell hordered
  let p : ℕ → ℕ := fun r => (q r).toNat
  have hcast (r : ℕ) : (p r : ℤ) = q r := Int.toNat_of_nonneg (hnonneg r)
  have hp0 : p 0 = 0 := by simp [p, hq0]
  have hpm : p m = ell := by simp [p, hqm]
  have hpmono : Monotone p := by
    intro r s hrs
    exact Int.toNat_le_toNat (hmono hrs)
  have hpbound (r : ℕ) : p r ≤ r := by
    have hi := (hlip 0 r (Nat.zero_le r)).2
    have hc := hcast r
    simp only [hq0, Int.natCast_zero, sub_zero] at hi
    omega
  have hplip (r s : ℕ) (hrs : r ≤ s) : p s - p r ≤ s - r := by
    have hi := (hlip r s hrs).2
    have hr := hcast r
    have hs := hcast s
    have hm := hpmono hrs
    omega
  refine ⟨p, hp0, hpm, hpmono, hpbound, hplip, ?_⟩
  intro j r
  have hc : (p r : ℝ) = (q r : ℝ) := by exact_mod_cast hcast r
  simpa only [hc] using herr j r

theorem nat_complement_mono (q : ℕ → ℕ)
    (hbound : ∀ r, q r ≤ r)
    (hlip : ∀ r s, r ≤ s → q s - q r ≤ s - r) :
    Monotone (fun r => r - q r) := by
  intro r s hrs
  change r - q r ≤ s - q s
  have hr := hbound r
  have hs := hbound s
  have hl := hlip r s hrs
  omega

end

end Planar
