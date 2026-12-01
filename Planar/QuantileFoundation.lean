import Planar.RandomizedCDF
import Mathlib.Probability.CDF

/-!
# Actual right quantiles for Borel probability measures on the unit interval

The strict superlevel definition of a right quantile is established through
an infimum argument for a Stieltjes distribution function. The proof includes
atoms and the endpoint t = 0. No quantile-existence assumption is introduced.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped unitInterval ENNReal Topology

namespace Planar

/-- A right-quantile cut for a Stieltjes distribution supported on `[0,1]`. -/
theorem stieltjes_right_quantile_cut (F : StieltjesFunction)
    (hnegative : ∀ x : ℝ, x < 0 → F x = 0) (hone : F 1 = 1)
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ q : ℝ, q ∈ Icc (0 : ℝ) 1 ∧
      Function.leftLim F q ≤ t ∧ t ≤ F q ∧
      (∀ x : ℝ, x < q → F x ≤ t) ∧
      (∀ x : ℝ, q < x → t < Function.leftLim F x) := by
  let S : Set ℝ := {x | t < F x}
  have hmem_one : (1 : ℝ) ∈ S := by simpa [S, hone] using ht1
  have hnonempty : S.Nonempty := ⟨1, hmem_one⟩
  have hzero_lower : ∀ x ∈ S, (0 : ℝ) ≤ x := by
    intro x hx
    change t < F x at hx
    by_contra h
    have hxneg : x < 0 := lt_of_not_ge h
    rw [hnegative x hxneg] at hx
    linarith
  have hbounded : BddBelow S := ⟨0, hzero_lower⟩
  let q : ℝ := sInf S
  have hq0 : 0 ≤ q := le_csInf hnonempty hzero_lower
  have hq1 : q ≤ 1 := csInf_le hbounded hmem_one
  have hbelow : ∀ x : ℝ, x < q → F x ≤ t := by
    intro x hx
    by_contra h
    have hxt : t < F x := lt_of_not_ge h
    have hqx : q ≤ x := csInf_le hbounded hxt
    linarith
  have hleft : Function.leftLim F q ≤ t := by
    apply le_of_tendsto (F.mono.tendsto_leftLim q)
    filter_upwards [@self_mem_nhdsWithin ℝ _ q (Iio q)] with x hx
    exact hbelow x hx
  have hright : t ≤ F q := by
    rw [← StieltjesFunction.iInf_Ioi_eq F q]
    apply le_ciInf
    intro x
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hnonempty x.property
    exact (show t < F y from hy).le.trans (F.mono hyx.le)
  have habove : ∀ x : ℝ, q < x → t < Function.leftLim F x := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hnonempty hx
    exact (show t < F y from hy).trans_le (F.mono.le_leftLim hyx)
  exact ⟨q, ⟨hq0, hq1⟩, hleft, hright, hbelow, habove⟩

/-- The ordinary real CDF after including the unit interval into the real line. -/
def marginalCDF (μ : Measure I) : StieltjesFunction :=
  ProbabilityTheory.cdf (μ.map ((↑) : I → ℝ))

/-- The Stieltjes CDF agrees with the actual closed-prefix marginal mass. -/
theorem marginalCDF_eq_right (μ : Measure I) [IsProbabilityMeasure μ] (x : I) :
    marginalCDF μ (x : ℝ) = marginalRight μ x := by
  letI : IsProbabilityMeasure (μ.map ((↑) : I → ℝ)) :=
    isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  rw [marginalCDF, ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply measurable_subtype_coe measurableSet_Iic]
  rfl

/-- CDF values vanish to the left of the unit interval. -/
theorem marginalCDF_negative (μ : Measure I) [IsProbabilityMeasure μ]
    (x : ℝ) (hx : x < 0) : marginalCDF μ x = 0 := by
  letI : IsProbabilityMeasure (μ.map ((↑) : I → ℝ)) :=
    isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  rw [marginalCDF, ProbabilityTheory.cdf_eq_real,
    map_measureReal_apply measurable_subtype_coe measurableSet_Iic]
  have hempty : ((↑) : I → ℝ) ⁻¹' Iic x = ∅ := by
    ext u
    simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
    have hu := u.property.1
    linarith
  rw [hempty]
  simp

theorem marginalRight_one (μ : Measure I) [IsProbabilityMeasure μ] :
    marginalRight μ 1 = 1 := by
  have hset : Iic (1 : I) = univ := by
    ext x
    simp only [mem_Iic, mem_univ, iff_true]
    exact x.property.2
  rw [marginalRight, hset]
  exact measureReal_univ_eq_one

theorem marginalCDF_one (μ : Measure I) [IsProbabilityMeasure μ] :
    marginalCDF μ 1 = 1 := by
  have h := marginalCDF_eq_right μ (1 : I)
  simpa [marginalRight_one] using h

/-- Left limits of an actual probability CDF equal open-prefix masses. -/
theorem cdf_leftLim_eq_real_Iio (ν : Measure ℝ) [IsProbabilityMeasure ν] (x : ℝ) :
    Function.leftLim (ProbabilityTheory.cdf ν) x = ν.real (Iio x) := by
  have hnonneg : 0 ≤ Function.leftLim (ProbabilityTheory.cdf ν) x :=
    (ProbabilityTheory.cdf_nonneg ν (x - 1)).trans
      ((ProbabilityTheory.cdf ν).mono.le_leftLim (sub_one_lt x))
  have hmeasure := StieltjesFunction.measure_Iio (ProbabilityTheory.cdf ν)
    (ProbabilityTheory.tendsto_cdf_atBot ν) x
  rw [ProbabilityTheory.measure_cdf, sub_zero] at hmeasure
  change Function.leftLim (ProbabilityTheory.cdf ν) x = (ν (Iio x)).toReal
  rw [hmeasure, ENNReal.toReal_ofReal hnonneg]

/-- The left limit of the included marginal CDF is the actual open marginal. -/
theorem marginalCDF_leftLim_eq_left (μ : Measure I) [IsProbabilityMeasure μ] (x : I) :
    Function.leftLim (marginalCDF μ) (x : ℝ) = marginalLeft μ x := by
  letI : IsProbabilityMeasure (μ.map ((↑) : I → ℝ)) :=
    isProbabilityMeasure_map measurable_subtype_coe.aemeasurable
  rw [marginalCDF, cdf_leftLim_eq_real_Iio,
    map_measureReal_apply measurable_subtype_coe measurableSet_Iio]
  rfl

/-- Every probability measure on `I` has an actual right-quantile cut,
including level zero and all atomic cases. -/
theorem exists_rightQuantileCut (μ : Measure I) [IsProbabilityMeasure μ]
    (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ q : I, RightQuantileCut μ t q := by
  obtain ⟨q, hq, hleft, hright, hbelow, habove⟩ :=
    stieltjes_right_quantile_cut (marginalCDF μ) (marginalCDF_negative μ)
      (marginalCDF_one μ) t ht0 ht1
  let qi : I := ⟨q, hq⟩
  refine ⟨qi, ?_, ?_, ?_, ?_⟩
  · rw [← marginalCDF_leftLim_eq_left μ qi]
    exact hleft
  · rw [← marginalCDF_eq_right μ qi]
    exact hright
  · intro x hx
    rw [← marginalCDF_eq_right μ x]
    exact hbelow (x : ℝ) hx
  · intro x hx
    rw [← marginalCDF_leftLim_eq_left μ x]
    exact habove (x : ℝ) hx

/-- The right quantile on `I`; the top endpoint is assigned to one. -/
def rightQuantile (μ : Measure I) [IsProbabilityMeasure μ] (t : I) : I :=
  if ht : (t : ℝ) < 1 then
    Classical.choose (exists_rightQuantileCut μ (t : ℝ) t.property.1 ht)
  else 1

theorem rightQuantile_cut (μ : Measure I) [IsProbabilityMeasure μ]
    (t : I) (ht : (t : ℝ) < 1) :
    RightQuantileCut μ (t : ℝ) (rightQuantile μ t) := by
  simpa only [rightQuantile, dif_pos ht] using
    Classical.choose_spec (exists_rightQuantileCut μ (t : ℝ) t.property.1 ht)

@[simp] theorem rightQuantile_one (μ : Measure I) [IsProbabilityMeasure μ] :
    rightQuantile μ 1 = 1 := by
  simp [rightQuantile]

theorem rightQuantile_mono (μ : Measure I) [IsProbabilityMeasure μ] :
    Monotone (rightQuantile μ) := by
  intro s t hst
  by_cases ht : (t : ℝ) < 1
  · have hs : (s : ℝ) < 1 := lt_of_le_of_lt hst ht
    have hcs := rightQuantile_cut μ s hs
    have hct := rightQuantile_cut μ t ht
    by_contra h
    have hqt : rightQuantile μ t < rightQuantile μ s := lt_of_not_ge h
    have hstrict := hct.2.2.2 (rightQuantile μ s) hqt
    have hle := hcs.1
    have hst' : (s : ℝ) ≤ (t : ℝ) := hst
    linarith
  · have hqt : rightQuantile μ t = 1 := by simp [rightQuantile, ht]
    rw [hqt]
    exact (rightQuantile μ s).property.2

theorem measurable_rightQuantile (μ : Measure I) [IsProbabilityMeasure μ] :
    Measurable (rightQuantile μ) :=
  (rightQuantile_mono μ).measurable

/-- Exact strict-preimage characterization; this avoids endpoint exceptions. -/
theorem rightQuantile_lt_iff (μ : Measure I) [IsProbabilityMeasure μ]
    (t x : I) : rightQuantile μ t < x ↔ (t : ℝ) < marginalLeft μ x := by
  by_cases ht : (t : ℝ) < 1
  · have hc := rightQuantile_cut μ t ht
    constructor
    · intro h
      exact hc.2.2.2 x h
    · intro h
      by_contra hnot
      have hxq : x ≤ rightQuantile μ t := le_of_not_gt hnot
      have hle := (marginalLeft_mono μ hxq).trans hc.1
      linarith
  · have hqt : rightQuantile μ t = 1 := by simp [rightQuantile, ht]
    rw [hqt]
    have ht1 : (t : ℝ) = 1 := le_antisymm t.property.2 (le_of_not_gt ht)
    have hx1 : marginalLeft μ x ≤ 1 :=
      (marginalLeft_le_right μ x).trans (marginalRight_le_one μ x)
    constructor
    · intro h
      have hx := x.property.2
      change (1 : ℝ) < (x : ℝ) at h
      linarith
    · intro h
      rw [ht1] at h
      linarith

/-- Applying the right quantile to the randomized rank never moves a point
strictly to its left. Equality almost everywhere follows later from the laws. -/
theorem le_rightQuantile_randomizedCDF (μ : Measure I) [IsProbabilityMeasure μ]
    (p : I × I) : p.1 ≤ rightQuantile μ (randomizedCDF μ p) := by
  by_contra h
  have hlt : rightQuantile μ (randomizedCDF μ p) < p.1 := lt_of_not_ge h
  have hstrict := (rightQuantile_lt_iff μ (randomizedCDF μ p) p.1).mp hlt
  have hle := (randomizedCDFReal_between μ p).1
  change randomizedCDFReal μ p < marginalLeft μ p.1 at hstrict
  linarith

end Planar
