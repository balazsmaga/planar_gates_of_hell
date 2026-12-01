import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Order.UpperLower.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.FieldSimp

/-!
# Measure-theoretic discrepancy definitions and transfer lemmas

All measures below are actual Borel measures on the unit square.  The empirical
measure has exactly the specified equal weights, including repeated nodes.
The monotone-map theorem is a transfer theorem: it does not assert the existence
of a uniform-marginal lift for an arbitrary measure.
-/

noncomputable section

open MeasureTheory Set Classical
open scoped BigOperators ENNReal unitInterval

namespace Planar

abbrev Square := I × I

/-- A closed initial rectangle in the unit square. -/
def lowerBox (x y : ℝ) : Set Square :=
  {p | (p.1 : ℝ) ≤ x ∧ (p.2 : ℝ) ≤ y}

theorem measurableSet_lowerBox (x y : ℝ) : MeasurableSet (lowerBox x y) := by
  exact (measurableSet_le (measurable_subtype_coe.comp measurable_fst)
    measurable_const).inter
    (measurableSet_le (measurable_subtype_coe.comp measurable_snd) measurable_const)

/-- The actual two-dimensional cumulative distribution function. -/
def cdf2 (μ : Measure Square) (x y : ℝ) : ℝ := μ.real (lowerBox x y)

/-- A uniform bound on all closed initial-rectangle errors. -/
def ClosedStarBound (μ ν : Measure Square) (C : ℝ) : Prop :=
  ∀ x y : ℝ, |cdf2 μ x y - cdf2 ν x y| ≤ C

/-- The stronger endpoint-independent version, using measurable lower sets.
It includes open and closed initial intervals and hence all rectangle endpoint
conventions. -/
def LowerStarBound (μ ν : Measure Square) (C : ℝ) : Prop :=
  ∀ s t : Set I, MeasurableSet s → MeasurableSet t →
    IsLowerSet s → IsLowerSet t → |μ.real (s ×ˢ t) - ν.real (s ×ˢ t)| ≤ C

/-- An equal-weight empirical Borel measure, with repetitions allowed. -/
def empirical {n : ℕ} (z : Fin n → Square) : Measure Square :=
  (n : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (z i)

theorem empirical_isProbabilityMeasure {n : ℕ} (hn : 0 < n)
    (z : Fin n → Square) : IsProbabilityMeasure (empirical z) where
  measure_univ := by
    classical
    simp only [empirical, Measure.smul_apply, Measure.finset_sum_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast hn.ne') (ENNReal.natCast_ne_top n)

theorem empirical_real_apply {n : ℕ} (z : Fin n → Square)
    (s : Set Square) (hs : MeasurableSet s) :
    (empirical z).real s = (∑ i, if z i ∈ s then (1 : ℝ) else 0) / n := by
  classical
  simp only [empirical, measureReal_ennreal_smul_apply, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, div_eq_mul_inv]
  rw [mul_comm]
  congr 1
  simp only [Measure.real, Measure.finset_sum_apply]
  rw [ENNReal.toReal_sum (by intro i hi; exact measure_ne_top (Measure.dirac (z i)) s)]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hz : z i ∈ s <;> simp [Measure.dirac_apply' _ hs, hz]

theorem map_empirical {n : ℕ} (z : Fin n → Square)
    (f : Square → Square) (hf : Measurable f) :
    (empirical z).map f = empirical (f ∘ z) := by
  classical
  have hsum : ∀ s : Finset (Fin n),
      (∑ i ∈ s, Measure.dirac (z i)).map f =
        ∑ i ∈ s, Measure.dirac (f (z i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, Measure.map_add _ _ hf,
          Measure.map_dirac hf, ih]
  simpa [empirical, Measure.map_smul, Function.comp_def] using
    congrArg (fun μ : Measure Square => (n : ℝ≥0∞)⁻¹ • μ) (hsum Finset.univ)

theorem lowerStarBound_closedStarBound {μ ν : Measure Square} {C : ℝ}
    (h : LowerStarBound μ ν C) : ClosedStarBound μ ν C := by
  intro x y
  let s : Set I := {u | (u : ℝ) ≤ x}
  let t : Set I := {u | (u : ℝ) ≤ y}
  have hs : MeasurableSet s := measurableSet_le measurable_subtype_coe measurable_const
  have ht : MeasurableSet t := measurableSet_le measurable_subtype_coe measurable_const
  have hsl : IsLowerSet s := by
    intro a b hab hb
    change (b : ℝ) ≤ x
    change (a : ℝ) ≤ x at hb
    exact le_trans hab hb
  have htl : IsLowerSet t := by
    intro a b hab hb
    change (b : ℝ) ≤ y
    change (a : ℝ) ≤ y at hb
    exact le_trans hab hb
  exact h s t hs ht hsl htl

/-- Coordinatewise monotone measurable pushforwards cannot increase the
endpoint-independent star discrepancy. -/
theorem lowerStarBound_map {μ ν : Measure Square} {C : ℝ}
    (q₁ q₂ : I → I) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hm₁ : Monotone q₁) (hm₂ : Monotone q₂)
    (h : LowerStarBound μ ν C) :
    LowerStarBound (μ.map (Prod.map q₁ q₂)) (ν.map (Prod.map q₁ q₂)) C := by
  intro s t hs ht hsl htl
  have hmap : Measurable (Prod.map q₁ q₂) := hq₁.prodMap hq₂
  rw [map_measureReal_apply hmap (hs.prod ht),
    map_measureReal_apply hmap (hs.prod ht)]
  exact h (q₁ ⁻¹' s) (q₂ ⁻¹' t) (hs.preimage hq₁) (ht.preimage hq₂)
    (hsl.preimage hm₁) (htl.preimage hm₂)

/-- The preceding transfer preserves the precise equal-weight empirical form. -/
theorem lowerStarBound_map_empirical {μ : Measure Square} {C : ℝ}
    {n : ℕ} (z : Fin n → Square)
    (q₁ q₂ : I → I) (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hm₁ : Monotone q₁) (hm₂ : Monotone q₂)
    (h : LowerStarBound μ (empirical z) C) :
    LowerStarBound (μ.map (Prod.map q₁ q₂))
      (empirical ((Prod.map q₁ q₂) ∘ z)) C := by
  rw [← map_empirical z (Prod.map q₁ q₂) (hq₁.prodMap hq₂)]
  exact lowerStarBound_map q₁ q₂ hq₁ hq₂ hm₁ hm₂ h

/-- Uniform marginals expressed by the actual pushforward Borel measures. -/
def HasUniformMarginals (μ : Measure Square) : Prop :=
  μ.map Prod.fst = (volume : Measure I) ∧
    μ.map Prod.snd = (volume : Measure I)

theorem unitInterval_volume_Iic (a : I) :
    (volume : Measure I).real (Iic a) = (a : ℝ) := by
  have hemb : MeasurableEmbedding ((↑) : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have himage : ((↑) : I → ℝ) '' Iic a = Icc 0 (a : ℝ) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u.property.1, hu⟩
    · intro hx
      exact ⟨⟨x, hx.1, hx.2.trans a.property.2⟩, hx.2, rfl⟩
  rw [Measure.real, unitInterval.volume_def, hemb.comap_apply, himage, Real.volume_Icc]
  simp [a.property.1]

theorem uniform_marginal_fst (μ : Measure Square) (hμ : HasUniformMarginals μ)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    μ.real {p | (p.1 : ℝ) ≤ x} = x := by
  let a : I := ⟨x, hx⟩
  have hm := map_measureReal_apply (μ := μ) measurable_fst
    (measurableSet_Iic (a := a))
  rw [hμ.1] at hm
  simpa only [a, Set.preimage, Set.mem_Iic] using hm.symm.trans (unitInterval_volume_Iic a)

theorem uniform_marginal_snd (μ : Measure Square) (hμ : HasUniformMarginals μ)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
    μ.real {p | (p.2 : ℝ) ≤ y} = y := by
  let a : I := ⟨y, hy⟩
  have hm := map_measureReal_apply (μ := μ) measurable_snd
    (measurableSet_Iic (a := a))
  rw [hμ.2] at hm
  simpa only [a, Set.preimage, Set.mem_Iic] using hm.symm.trans (unitInterval_volume_Iic a)

theorem cdf2_top_right (μ : Measure Square) (hμ : HasUniformMarginals μ)
    (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : cdf2 μ x 1 = x := by
  have heq : lowerBox x 1 = {p : Square | (p.1 : ℝ) ≤ x} := by
    ext p
    simp [lowerBox, p.2.property.2]
  rw [cdf2, heq]
  exact uniform_marginal_fst μ hμ x hx

theorem cdf2_top_left (μ : Measure Square) (hμ : HasUniformMarginals μ)
    (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : cdf2 μ 1 y = y := by
  have heq : lowerBox 1 y = {p : Square | (p.2 : ℝ) ≤ y} := by
    ext p
    simp [lowerBox, p.1.property.2]
  rw [cdf2, heq]
  exact uniform_marginal_snd μ hμ y hy

theorem cdf2_zero_right (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) (x : ℝ) : cdf2 μ x 0 = 0 := by
  have hsub : lowerBox x 0 ⊆ {p : Square | (p.2 : ℝ) ≤ 0} := by
    intro p hp
    exact hp.2
  have hle := measureReal_mono (μ := μ) hsub
  rw [uniform_marginal_snd μ hμ 0 (by constructor <;> norm_num)] at hle
  exact le_antisymm hle measureReal_nonneg

theorem cdf2_zero_left (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) (y : ℝ) : cdf2 μ 0 y = 0 := by
  have hsub : lowerBox 0 y ⊆ {p : Square | (p.1 : ℝ) ≤ 0} := by
    intro p hp
    exact hp.1
  have hle := measureReal_mono (μ := μ) hsub
  rw [uniform_marginal_fst μ hμ 0 (by constructor <;> norm_num)] at hle
  exact le_antisymm hle measureReal_nonneg

/-- Inclusion-exclusion for an actual finite measure and products of nested sets. -/
theorem measureReal_prod_diff (μ : Measure Square) [IsFiniteMeasure μ]
    {s₀ s₁ t₀ t₁ : Set I} (hs : s₀ ⊆ s₁) (ht : t₀ ⊆ t₁)
    (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁)
    (ht₀ : MeasurableSet t₀) (ht₁ : MeasurableSet t₁) :
    μ.real ((s₁ \ s₀) ×ˢ (t₁ \ t₀)) =
      μ.real (s₁ ×ˢ t₁) - μ.real (s₀ ×ˢ t₁) -
        μ.real (s₁ ×ˢ t₀) + μ.real (s₀ ×ˢ t₀) := by
  have hleft (t : Set I) :
      (s₁ \ s₀) ×ˢ t = (s₁ ×ˢ t) \ (s₀ ×ˢ t) := by
    ext p
    simp only [mem_prod, mem_diff]
    tauto
  have hright : (s₁ \ s₀) ×ˢ (t₁ \ t₀) =
      ((s₁ \ s₀) ×ˢ t₁) \ ((s₁ \ s₀) ×ˢ t₀) := by
    ext p
    simp only [mem_prod, mem_diff]
    tauto
  rw [hright, measureReal_diff (Set.prod_mono_right ht) ((hs₁.diff hs₀).prod ht₀)]
  rw [hleft t₁, hleft t₀,
    measureReal_diff (Set.prod_mono_left hs) (hs₀.prod ht₁),
    measureReal_diff (Set.prod_mono_left hs) (hs₀.prod ht₀)]
  ring

theorem abs_four_terms_le (a b c d : ℝ) :
    |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
  have h₁ := abs_sub a b
  have h₂ := abs_sub (a - b) c
  have h₃ := abs_add (a - b - c) d
  linarith

/-- All interval endpoint conventions are covered by differences of lower sets. -/
theorem lowerStarBound_rect_diff {μ ν : Measure Square}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ}
    (h : LowerStarBound μ ν C)
    {s₀ s₁ t₀ t₁ : Set I} (hs : s₀ ⊆ s₁) (ht : t₀ ⊆ t₁)
    (hs₀ : MeasurableSet s₀) (hs₁ : MeasurableSet s₁)
    (ht₀ : MeasurableSet t₀) (ht₁ : MeasurableSet t₁)
    (hl₀ : IsLowerSet s₀) (hl₁ : IsLowerSet s₁)
    (hm₀ : IsLowerSet t₀) (hm₁ : IsLowerSet t₁) :
    |μ.real ((s₁ \ s₀) ×ˢ (t₁ \ t₀)) -
      ν.real ((s₁ \ s₀) ×ˢ (t₁ \ t₀))| ≤ 4 * C := by
  rw [measureReal_prod_diff μ hs ht hs₀ hs₁ ht₀ ht₁,
    measureReal_prod_diff ν hs ht hs₀ hs₁ ht₀ ht₁]
  have h₁ := h s₁ t₁ hs₁ ht₁ hl₁ hm₁
  have h₂ := h s₀ t₁ hs₀ ht₁ hl₀ hm₁
  have h₃ := h s₁ t₀ hs₁ ht₀ hl₁ hm₀
  have h₄ := h s₀ t₀ hs₀ ht₀ hl₀ hm₀
  have hsum := abs_four_terms_le
    (μ.real (s₁ ×ˢ t₁) - ν.real (s₁ ×ˢ t₁))
    (μ.real (s₀ ×ˢ t₁) - ν.real (s₀ ×ˢ t₁))
    (μ.real (s₁ ×ˢ t₀) - ν.real (s₁ ×ˢ t₀))
    (μ.real (s₀ ×ˢ t₀) - ν.real (s₀ ×ˢ t₀))
  have heq :
      μ.real (s₁ ×ˢ t₁) - μ.real (s₀ ×ˢ t₁) - μ.real (s₁ ×ˢ t₀) +
          μ.real (s₀ ×ˢ t₀) -
        (ν.real (s₁ ×ˢ t₁) - ν.real (s₀ ×ˢ t₁) - ν.real (s₁ ×ˢ t₀) +
          ν.real (s₀ ×ˢ t₀)) =
      (μ.real (s₁ ×ˢ t₁) - ν.real (s₁ ×ˢ t₁)) -
        (μ.real (s₀ ×ˢ t₁) - ν.real (s₀ ×ˢ t₁)) -
        (μ.real (s₁ ×ˢ t₀) - ν.real (s₁ ×ˢ t₀)) +
        (μ.real (s₀ ×ˢ t₀) - ν.real (s₀ ×ˢ t₀)) := by ring
  rw [heq]
  linarith

/-- The ordinary closed rectangle version of the four-prefix estimate. -/
theorem lowerStarBound_closed_rectangle {μ ν : Measure Square}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ}
    (h : LowerStarBound μ ν C) (a b c d : I) (hab : a ≤ b) (hcd : c ≤ d) :
    |μ.real (Icc a b ×ˢ Icc c d) - ν.real (Icc a b ×ˢ Icc c d)| ≤ 4 * C := by
  have hs : Iio a ⊆ Iic b := by intro x hx; exact (le_of_lt hx).trans hab
  have ht : Iio c ⊆ Iic d := by intro x hx; exact (le_of_lt hx).trans hcd
  have heq₁ : Iic b \ Iio a = Icc a b := by ext x; simp [and_comm]
  have heq₂ : Iic d \ Iio c = Icc c d := by ext x; simp [and_comm]
  simpa only [heq₁, heq₂] using lowerStarBound_rect_diff h hs ht
    measurableSet_Iio measurableSet_Iic measurableSet_Iio measurableSet_Iic
    (isLowerSet_Iio a) (isLowerSet_Iic b) (isLowerSet_Iio c) (isLowerSet_Iic d)

/-- The nonnegative cell increments needed by the finite matrix theorem. -/
theorem cdf2_supermodular (μ : Measure Square) [IsFiniteMeasure μ]
    (a b c d : ℝ) (hab : a ≤ b) (hcd : c ≤ d) :
    0 ≤ cdf2 μ b d - cdf2 μ a d - cdf2 μ b c + cdf2 μ a c := by
  let s₀ : Set I := {x | (x : ℝ) ≤ a}
  let s₁ : Set I := {x | (x : ℝ) ≤ b}
  let t₀ : Set I := {x | (x : ℝ) ≤ c}
  let t₁ : Set I := {x | (x : ℝ) ≤ d}
  have hs : s₀ ⊆ s₁ := by intro x hx; exact hx.trans hab
  have ht : t₀ ⊆ t₁ := by intro x hx; exact hx.trans hcd
  have hm (r : ℝ) : MeasurableSet {x : I | (x : ℝ) ≤ r} :=
    measurableSet_le measurable_subtype_coe measurable_const
  have hid := measureReal_prod_diff μ hs ht (hm a) (hm b) (hm c) (hm d)
  have hn : 0 ≤ μ.real ((s₁ \ s₀) ×ˢ (t₁ \ t₀)) := measureReal_nonneg
  rw [hid] at hn
  exact hn

theorem cdf2_mono_fst (μ : Measure Square) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (y : ℝ) : cdf2 μ a y ≤ cdf2 μ b y := by
  exact measureReal_mono (fun p hp => ⟨hp.1.trans hab, hp.2⟩) (measure_ne_top μ _)

theorem cdf2_mono_snd (μ : Measure Square) [IsFiniteMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (x : ℝ) : cdf2 μ x a ≤ cdf2 μ x b := by
  exact measureReal_mono (fun p hp => ⟨hp.1, hp.2.trans hab⟩) (measure_ne_top μ _)

theorem cdf2_increment_fst (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) {a b y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    cdf2 μ b y - cdf2 μ a y ≤ b - a := by
  have h := cdf2_supermodular μ a b y 1 hab hy.2
  rw [cdf2_top_right μ hμ b hb, cdf2_top_right μ hμ a ha] at h
  linarith

theorem cdf2_increment_snd (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) {a b x : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (hab : a ≤ b) :
    cdf2 μ x b - cdf2 μ x a ≤ b - a := by
  have h := cdf2_supermodular μ x 1 a b hx.2 hab
  rw [cdf2_top_left μ hμ b hb, cdf2_top_left μ hμ a ha] at h
  linarith

theorem cdf2_lipschitz_fst (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) {a b y : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) :
    |cdf2 μ a y - cdf2 μ b y| ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · have hm := cdf2_mono_fst μ hab y
    have hi := cdf2_increment_fst μ hμ ha hb hy hab
    rw [abs_of_nonpos (sub_nonpos.mpr hm), abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · have hm := cdf2_mono_fst μ hba y
    have hi := cdf2_increment_fst μ hμ hb ha hy hba
    rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hi

theorem cdf2_lipschitz_snd (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) {a b x : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    |cdf2 μ x a - cdf2 μ x b| ≤ |a - b| := by
  rcases le_total a b with hab | hba
  · have hm := cdf2_mono_snd μ hab x
    have hi := cdf2_increment_snd μ hμ ha hb hx hab
    rw [abs_of_nonpos (sub_nonpos.mpr hm), abs_of_nonpos (sub_nonpos.mpr hab)]
    linarith
  · have hm := cdf2_mono_snd μ hba x
    have hi := cdf2_increment_snd μ hμ hb ha hx hba
    rw [abs_of_nonneg (sub_nonneg.mpr hm), abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hi

theorem cdf2_lipschitz (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) {x y u v : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1) :
    |cdf2 μ x y - cdf2 μ u v| ≤ |x - u| + |y - v| := by
  have ht := abs_sub_le (cdf2 μ x y) (cdf2 μ u y) (cdf2 μ u v)
  have h₁ := cdf2_lipschitz_fst μ hμ hx hu hy
  have h₂ := cdf2_lipschitz_snd μ hμ hy hv hu
  linarith

/-- The cell matrix of a uniform-marginal measure, written as CDF increments. -/
def measureCellMatrix (μ : Measure Square) (n : ℕ) (i j : Fin n) : ℝ :=
  n * (cdf2 μ ((i.val + 1 : ℝ) / n) ((j.val + 1 : ℝ) / n) -
    cdf2 μ ((i.val : ℝ) / n) ((j.val + 1 : ℝ) / n) -
    cdf2 μ ((i.val + 1 : ℝ) / n) ((j.val : ℝ) / n) +
    cdf2 μ ((i.val : ℝ) / n) ((j.val : ℝ) / n))

theorem measureCellMatrix_nonneg (μ : Measure Square) [IsFiniteMeasure μ]
    (n : ℕ) (i j : Fin n) : 0 ≤ measureCellMatrix μ n i j := by
  apply mul_nonneg (Nat.cast_nonneg n)
  apply cdf2_supermodular
  · exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)
  · exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

theorem sum_fin_telescope (f : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, (f (i.val + 1) - f i.val)) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i + 1) - f i) n]
  exact Finset.sum_range_sub f n

theorem grid_coord_mem {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ n) :
    (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · exact div_nonneg (Nat.cast_nonneg k) hnR.le
  · exact (div_le_one hnR).2 (by exact_mod_cast hk)

theorem measureCellMatrix_row_sum (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) {n : ℕ} (hn : 0 < n) (i : Fin n) :
    ∑ j : Fin n, measureCellMatrix μ n i j = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hi₀ := grid_coord_mem hn (Nat.le_of_lt i.isLt)
  have hi₁ := grid_coord_mem hn (Nat.succ_le_of_lt i.isLt)
  let f : ℕ → ℝ := fun j =>
    cdf2 μ ((i.val + 1 : ℝ) / n) ((j : ℝ) / n) -
      cdf2 μ ((i.val : ℝ) / n) ((j : ℝ) / n)
  have hentry (j : Fin n) : measureCellMatrix μ n i j =
      (n : ℝ) * (f (j.val + 1) - f j.val) := by
    simp only [measureCellMatrix, f, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hentry]
  rw [← Finset.mul_sum, sum_fin_telescope]
  simp only [f, div_self hnR, Nat.cast_zero, zero_div,
    cdf2_zero_right μ hμ]
  rw [cdf2_top_right μ hμ _ (by simpa using hi₁), cdf2_top_right μ hμ _ hi₀]
  field_simp [hnR]

theorem measureCellMatrix_col_sum (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) {n : ℕ} (hn : 0 < n) (j : Fin n) :
    ∑ i : Fin n, measureCellMatrix μ n i j = 1 := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hj₀ := grid_coord_mem hn (Nat.le_of_lt j.isLt)
  have hj₁ := grid_coord_mem hn (Nat.succ_le_of_lt j.isLt)
  let f : ℕ → ℝ := fun i =>
    cdf2 μ ((i : ℝ) / n) ((j.val + 1 : ℝ) / n) -
      cdf2 μ ((i : ℝ) / n) ((j.val : ℝ) / n)
  have hentry (i : Fin n) : measureCellMatrix μ n i j =
      (n : ℝ) * (f (i.val + 1) - f i.val) := by
    simp only [measureCellMatrix, f, Nat.cast_add, Nat.cast_one]
    ring
  simp_rw [hentry]
  rw [← Finset.mul_sum, sum_fin_telescope]
  simp only [f, div_self hnR, Nat.cast_zero, zero_div,
    cdf2_zero_left μ hμ]
  rw [cdf2_top_left μ hμ _ (by simpa using hj₁), cdf2_top_left μ hμ _ hj₀]
  field_simp [hnR]

/-- Matrix prefixes in the same `Fin n`/natural-cut convention as the finite theorem. -/
def measureMatrixPrefix {n : ℕ} (A : Fin n → Fin n → ℝ) (k l : ℕ) : ℝ :=
  ∑ i, ∑ j, if i.val < k ∧ j.val < l then A i j else 0

theorem sum_fin_cut (f : ℕ → ℝ) {n k : ℕ} (hk : k ≤ n) :
    (∑ i : Fin n, if i.val < k then f i.val else 0) = ∑ i ∈ Finset.range k, f i := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then f i else 0) n,
    ← Finset.sum_filter]
  have hfilter : (Finset.range n).filter (fun i => i < k) = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨hi.trans_le hk, hi⟩⟩
  rw [hfilter]

theorem double_sum_fin_cut (f : ℕ → ℕ → ℝ) {n k l : ℕ}
    (hk : k ≤ n) (hl : l ≤ n) :
    (∑ i : Fin n, ∑ j : Fin n,
      if i.val < k ∧ j.val < l then f i.val j.val else 0) =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l, f i j := by
  have hinner (i : Fin n) :
      (∑ j : Fin n, if i.val < k ∧ j.val < l then f i.val j.val else 0) =
        if i.val < k then (∑ j ∈ Finset.range l, f i.val j) else 0 := by
    by_cases hi : i.val < k
    · simp only [hi, true_and, if_true]
      exact sum_fin_cut (f i.val) hl
    · simp [hi]
  simp_rw [hinner]
  exact sum_fin_cut (fun i => ∑ j ∈ Finset.range l, f i j) hk

theorem sum_double_increment (f : ℕ → ℕ → ℝ) (k l : ℕ) :
    (∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
      (f (i + 1) (j + 1) - f i (j + 1) - f (i + 1) j + f i j)) =
      f k l - f 0 l - f k 0 + f 0 0 := by
  have hinner (i : ℕ) :
      (∑ j ∈ Finset.range l,
        (f (i + 1) (j + 1) - f i (j + 1) - f (i + 1) j + f i j)) =
        (f (i + 1) l - f i l) - (f (i + 1) 0 - f i 0) := by
    convert Finset.sum_range_sub (fun j => f (i + 1) j - f i j) l using 1
    apply Finset.sum_congr rfl
    intro j hj
    ring
  simp_rw [hinner]
  rw [Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => f i l) k,
    Finset.sum_range_sub (fun i => f i 0) k]
  ring

/-- The CDF-to-cell construction reproduces every grid CDF value exactly. -/
theorem measureCellMatrix_prefix (μ : Measure Square) [IsFiniteMeasure μ]
    (hμ : HasUniformMarginals μ) (n : ℕ) {k l : ℕ} (hk : k ≤ n) (hl : l ≤ n) :
    measureMatrixPrefix (measureCellMatrix μ n) k l =
      n * cdf2 μ ((k : ℝ) / n) ((l : ℝ) / n) := by
  let f : ℕ → ℕ → ℝ := fun i j => cdf2 μ ((i : ℝ) / n) ((j : ℝ) / n)
  calc
    measureMatrixPrefix (measureCellMatrix μ n) k l =
      ∑ i ∈ Finset.range k, ∑ j ∈ Finset.range l,
        (n : ℝ) * (f (i + 1) (j + 1) - f i (j + 1) - f (i + 1) j + f i j) := by
          simpa only [measureMatrixPrefix, measureCellMatrix, f,
            Nat.cast_add, Nat.cast_one] using
            double_sum_fin_cut
              (fun i j => (n : ℝ) *
                (f (i + 1) (j + 1) - f i (j + 1) - f (i + 1) j + f i j)) hk hl
    _ = (n : ℝ) * (f k l - f 0 l - f k 0 + f 0 0) := by
      simp_rw [← Finset.mul_sum]
      rw [sum_double_increment]
    _ = n * cdf2 μ ((k : ℝ) / n) ((l : ℝ) / n) := by
      simp only [f, Nat.cast_zero, zero_div, cdf2_zero_left μ hμ,
        cdf2_zero_right μ hμ, sub_zero, add_zero]

end Planar
