import Planar.MeasureTransfer

/-!
# The randomized cumulative distribution transform

Atoms are split using an additional uniform coordinate.  The central event
identity is proved exactly, including zero-mass quantile points.  The eventual
uniformity theorem only needs one-dimensional quantile cuts, proved separately.
-/

noncomputable section
open MeasureTheory Set
open scoped unitInterval ENNReal
namespace Planar

def marginalLeft (μ : Measure I) (x : I) : ℝ := μ.real (Iio x)
def marginalRight (μ : Measure I) (x : I) : ℝ := μ.real (Iic x)

theorem marginalLeft_mono (μ : Measure I) [IsFiniteMeasure μ] : Monotone (marginalLeft μ) := by
  intro x y hxy
  exact measureReal_mono (fun z hz => lt_of_lt_of_le hz hxy)

theorem marginalRight_mono (μ : Measure I) [IsFiniteMeasure μ] : Monotone (marginalRight μ) := by
  intro x y hxy
  exact measureReal_mono (fun z hz => le_trans hz hxy)

theorem marginalLeft_le_right (μ : Measure I) [IsFiniteMeasure μ] (x : I) :
    marginalLeft μ x ≤ marginalRight μ x := by
  apply measureReal_mono (μ := μ)
  intro z hz
  change z ≤ x
  exact le_of_lt hz

theorem marginalLeft_nonneg (μ : Measure I) (x : I) : 0 ≤ marginalLeft μ x :=
  measureReal_nonneg

theorem marginalRight_le_one (μ : Measure I) [IsProbabilityMeasure μ] (x : I) :
    marginalRight μ x ≤ 1 := by
  have h := measureReal_mono (μ := μ) (subset_univ (Iic x))
  simpa [marginalRight] using h

theorem marginalRight_eq_left_add_atom (μ : Measure I) [IsFiniteMeasure μ] (x : I) :
    marginalRight μ x = marginalLeft μ x + μ.real {x} := by
  have heq : Iic x = Iio x ∪ {x} := by
    ext y
    simp only [mem_Iic, mem_union, mem_Iio, mem_singleton_iff]
    exact le_iff_lt_or_eq
  have hd : Disjoint (Iio x) ({x} : Set I) := by
    apply disjoint_left.mpr
    intro y hy hx
    have he : y = x := mem_singleton_iff.mp hx
    subst y
    exact (lt_irrefl x) hy
  unfold marginalRight marginalLeft
  rw [heq, measureReal_union hd (measurableSet_singleton x)]

def randomizedCDFReal (μ : Measure I) (p : I × I) : ℝ :=
  marginalLeft μ p.1 + (p.2 : ℝ) * (marginalRight μ p.1 - marginalLeft μ p.1)

theorem randomizedCDFReal_between (μ : Measure I) [IsFiniteMeasure μ] (p : I × I) :
    marginalLeft μ p.1 ≤ randomizedCDFReal μ p ∧
    randomizedCDFReal μ p ≤ marginalRight μ p.1 := by
  have hdiff : 0 ≤ marginalRight μ p.1 - marginalLeft μ p.1 :=
    sub_nonneg.mpr (marginalLeft_le_right μ p.1)
  have hp0 := p.2.property.1
  have hp1 := p.2.property.2
  unfold randomizedCDFReal
  constructor
  · nlinarith [mul_nonneg hp0 hdiff]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hp1) hdiff]

theorem measurable_randomizedCDFReal (μ : Measure I) [IsFiniteMeasure μ] :
    Measurable (randomizedCDFReal μ) := by
  exact ((marginalLeft_mono μ).measurable.comp measurable_fst).add
    ((measurable_subtype_coe.comp measurable_snd).mul
      (((marginalRight_mono μ).measurable.comp measurable_fst).sub
        ((marginalLeft_mono μ).measurable.comp measurable_fst)))

def randomizedCDF (μ : Measure I) [IsProbabilityMeasure μ] (p : I × I) : I :=
  ⟨randomizedCDFReal μ p,
    (marginalLeft_nonneg μ p.1).trans (randomizedCDFReal_between μ p).1,
    (randomizedCDFReal_between μ p).2.trans (marginalRight_le_one μ p.1)⟩

@[simp] theorem coe_randomizedCDF (μ : Measure I) [IsProbabilityMeasure μ] (p : I × I) :
    (randomizedCDF μ p : ℝ) = randomizedCDFReal μ p := rfl

theorem measurable_randomizedCDF (μ : Measure I) [IsProbabilityMeasure μ] :
    Measurable (randomizedCDF μ) :=
  (measurable_randomizedCDFReal μ).subtype_mk

/-- A right quantile cut includes precise inequalities on both sides. -/
def RightQuantileCut (μ : Measure I) (t : ℝ) (q : I) : Prop :=
  marginalLeft μ q ≤ t ∧ t ≤ marginalRight μ q ∧
  (∀ x, x < q → marginalRight μ x ≤ t) ∧
  (∀ x, q < x → t < marginalLeft μ x)

/-- The event at a right quantile is the disjoint union of a full initial
strip and a fractional part of the quantile atom. -/
theorem randomizedCDF_event (μ : Measure I) [IsProbabilityMeasure μ]
    (t : ℝ) (q : I) (hq : RightQuantileCut μ t q) :
    ∃ a : I,
      {p : I × I | randomizedCDFReal μ p ≤ t} =
        (Iio q ×ˢ (univ : Set I)) ∪ ({q} ×ˢ Iic a) ∧
      marginalLeft μ q + μ.real {q} * (a : ℝ) = t := by
  have hjump := marginalRight_eq_left_add_atom μ q
  have hatom : 0 ≤ μ.real {q} := measureReal_nonneg
  have hex : ∃ a : I,
      marginalLeft μ q + μ.real {q} * (a : ℝ) = t ∧
      (∀ u : I, marginalLeft μ q + (u : ℝ) * μ.real {q} ≤ t ↔ u ≤ a) := by
    by_cases ha : μ.real {q} = 0
    · have ht : t = marginalLeft μ q := by
        have h1 := hq.1
        have h2 := hq.2.1
        rw [ha] at hjump
        linarith
      refine ⟨1, ?_, ?_⟩
      · simp [ha, ht]
      · intro u
        constructor
        · intro _; exact u.property.2
        · intro _; simp [ha, ht]
    · have hapos : 0 < μ.real {q} := lt_of_le_of_ne hatom (Ne.symm ha)
      let ar : ℝ := (t - marginalLeft μ q) / μ.real {q}
      have har0 : 0 ≤ ar := div_nonneg (sub_nonneg.mpr hq.1) hatom
      have har1 : ar ≤ 1 := by
        apply (div_le_iff₀ hapos).mpr
        have h := hq.2.1
        linarith
      let a : I := ⟨ar, har0, har1⟩
      have hsolve : marginalLeft μ q + μ.real {q} * (a : ℝ) = t := by
        dsimp [a, ar]
        rw [mul_div_cancel₀ _ ha]
        ring
      refine ⟨a, hsolve, ?_⟩
      intro u
      change marginalLeft μ q + (u : ℝ) * μ.real {q} ≤ t ↔ (u : ℝ) ≤ (a : ℝ)
      constructor
      · intro hu
        nlinarith
      · intro hu
        nlinarith
  obtain ⟨a, haeq, haiff⟩ := hex
  refine ⟨a, ?_, haeq⟩
  ext p
  have hb := randomizedCDFReal_between μ p
  rcases lt_trichotomy p.1 q with hlt | heq | hgt
  · have ht : randomizedCDFReal μ p ≤ t := hb.2.trans (hq.2.2.1 p.1 hlt)
    simp only [mem_setOf_eq, mem_union, mem_prod, mem_Iio, mem_univ, and_true,
      mem_singleton_iff, mem_Iic]
    exact iff_of_true ht (Or.inl hlt)
  · have hp : randomizedCDFReal μ p = marginalLeft μ q + (p.2 : ℝ) * μ.real {q} := by
      dsimp [randomizedCDFReal]
      rw [heq, hjump]
      ring
    simp only [mem_setOf_eq, mem_union, mem_prod, mem_Iio, mem_univ, and_true,
      mem_singleton_iff, mem_Iic, heq, lt_self_iff_false, false_or, true_and, hp]
    exact haiff p.2
  · have ht : ¬ randomizedCDFReal μ p ≤ t := by
      have h := hq.2.2.2 p.1 hgt
      linarith
    have hnotlt : ¬ p.1 < q := not_lt_of_ge hgt.le
    have hnoteq : p.1 ≠ q := ne_of_gt hgt
    simp [ht, hnotlt, hnoteq]

/-- Exact distribution-function evaluation, valid also at atoms. -/
theorem randomizedCDF_cdf_at_cut (μ : Measure I) [IsProbabilityMeasure μ]
    (t : ℝ) (q : I) (hq : RightQuantileCut μ t q) :
    (μ.prod (volume : Measure I)).real
      {p : I × I | randomizedCDFReal μ p ≤ t} = t := by
  obtain ⟨a, hevent, ha⟩ := randomizedCDF_event μ t q hq
  have hd : Disjoint (Iio q ×ˢ (univ : Set I)) ({q} ×ˢ Iic a) := by
    apply disjoint_left.mpr
    intro p hp hq'
    have he : p.1 = q := mem_singleton_iff.mp hq'.1
    exact (ne_of_lt hp.1) he
  rw [hevent, measureReal_union hd ((measurableSet_singleton q).prod measurableSet_Iic),
    measureReal_prod_prod, measureReal_prod_prod,
    measureReal_univ_eq_one, mul_one, unitInterval_volume_Iic]
  exact ha

/-- Quantile cuts imply that the randomized CDF is exactly uniform. -/
theorem randomizedCDF_uniform_of_cuts (μ : Measure I) [IsProbabilityMeasure μ]
    (hcuts : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ q : I, RightQuantileCut μ t q) :
    (μ.prod (volume : Measure I)).map (randomizedCDF μ) = (volume : Measure I) := by
  apply Measure.ext_of_Iic
  intro a
  by_cases ha : (a : ℝ) < 1
  · obtain ⟨q, hq⟩ := hcuts (a : ℝ) a.property.1 ha
    apply (measureReal_eq_measureReal_iff).mp
    rw [map_measureReal_apply (measurable_randomizedCDF μ) measurableSet_Iic,
      unitInterval_volume_Iic]
    exact randomizedCDF_cdf_at_cut μ (a : ℝ) q hq
  · have htop : a = (1 : I) := by
      apply Subtype.ext
      change (a : ℝ) = 1
      exact le_antisymm a.property.2 (le_of_not_gt ha)
    have hfull : Iic a = (univ : Set I) := by
      subst a
      ext u
      simp only [mem_Iic, mem_univ, iff_true]
      exact u.property.2
    rw [hfull, Measure.map_apply (measurable_randomizedCDF μ) MeasurableSet.univ]
    simp

end Planar
