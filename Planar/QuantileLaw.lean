import Planar.RandomizedCDF

/-!
# Distribution of a quantile

An exact strict-initial-set relation determines the pushforward of uniform
measure.  This lemma is independent of the subsequent construction of the
right quantile and includes measures with atoms.
-/

noncomputable section
open MeasureTheory Set
open scoped unitInterval
namespace Planar

theorem unitInterval_volume_singleton (a : I) :
    (volume : Measure I) {a} = 0 := by
  have hemb : MeasurableEmbedding ((↑) : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  rw [unitInterval.volume_def, hemb.comap_apply, image_singleton]
  simp

theorem unitInterval_volume_Iio (a : I) :
    (volume : Measure I).real (Iio a) = (a : ℝ) := by
  have heq : (volume : Measure I) (Iio a) = (volume : Measure I) (Iic a) :=
    measure_congr (Iio_ae_eq_Iic' (unitInterval_volume_singleton a))
  change ((volume : Measure I) (Iio a)).toReal = (a : ℝ)
  rw [heq]
  exact unitInterval_volume_Iic a

/-- A measurable quantile with the correct strict sublevel sets transports
uniform measure to the given Borel probability measure. -/
theorem quantile_map_volume_of_lt_iff (μ : Measure I) [IsProbabilityMeasure μ]
    (q : I → I) (hq : Measurable q)
    (hiff : ∀ t x : I, q t < x ↔ (t : ℝ) < marginalLeft μ x) :
    (volume : Measure I).map q = μ := by
  let ν : Measure I := (volume : Measure I).map q
  letI : IsProbabilityMeasure ν := isProbabilityMeasure_map hq.aemeasurable
  have hio (x : I) : ν (Iio x) = μ (Iio x) := by
    apply (measureReal_eq_measureReal_iff).mp
    change ((volume : Measure I).map q).real (Iio x) = μ.real (Iio x)
    rw [map_measureReal_apply hq measurableSet_Iio]
    let a : I := ⟨marginalLeft μ x, marginalLeft_nonneg μ x,
      (marginalLeft_le_right μ x).trans (marginalRight_le_one μ x)⟩
    have heq : q ⁻¹' Iio x = Iio a := by
      ext t
      exact hiff t x
    rw [heq, unitInterval_volume_Iio]
    rfl
  change ν = μ
  apply Measure.ext_of_Ici
  intro x
  rw [← compl_Iio, measure_compl measurableSet_Iio, measure_compl measurableSet_Iio,
    measure_univ, measure_univ, hio]
  all_goals finiteness

end Planar
