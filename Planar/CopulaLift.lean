import Planar.MeasureTransfer
import Planar.QuantileFoundation
import Planar.QuantileLaw
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Uniform-marginal lifts and monotone reconstruction

The preliminary lemmas in this module assemble explicitly supplied
one-dimensional uniformizers and quantiles.  The final theorem instantiates
them with the constructions in `RandomizedCDF` and `RightQuantile`.
-/

noncomputable section

open MeasureTheory Set Classical
open scoped ENNReal unitInterval

namespace Planar

theorem integrable_unitInterval_coe {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (f : Ω → I) (hf : Measurable f) :
    Integrable (fun x => (f x : ℝ)) ρ := by
  apply (integrable_const (1 : ℝ)).mono'
    (measurable_subtype_coe.comp hf).aestronglyMeasurable
  filter_upwards [] with x
  change ‖(f x : ℝ)‖ ≤ 1
  rw [Real.norm_eq_abs, abs_of_nonneg (f x).property.1]
  exact (f x).property.2

/-- Ordered bounded random variables with the same distribution coincide almost surely. -/
theorem unitInterval_ae_eq_of_le_of_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (f g : Ω → I)
    (hf : Measurable f) (hg : Measurable g)
    (horder : ∀ x, f x ≤ g x) (hlaw : ρ.map f = ρ.map g) :
    f =ᵐ[ρ] g := by
  have hfi := integrable_unitInterval_coe ρ f hf
  have hgi := integrable_unitInterval_coe ρ g hg
  have hcoemeas : StronglyMeasurable (fun u : I => (u : ℝ)) :=
    measurable_subtype_coe.stronglyMeasurable
  have hint : (∫ x, (f x : ℝ) ∂ρ) = ∫ x, (g x : ℝ) ∂ρ := by
    calc
      (∫ x, (f x : ℝ) ∂ρ) = ∫ u : I, (u : ℝ) ∂(ρ.map f) :=
        (integral_map_of_stronglyMeasurable hf hcoemeas).symm
      _ = ∫ u : I, (u : ℝ) ∂(ρ.map g) := by rw [hlaw]
      _ = ∫ x, (g x : ℝ) ∂ρ :=
        integral_map_of_stronglyMeasurable hg hcoemeas
  have hreal : (fun x => (f x : ℝ)) =ᵐ[ρ] (fun x => (g x : ℝ)) :=
    (integral_eq_iff_of_ae_le hfi hgi (Filter.Eventually.of_forall horder)).mp hint
  filter_upwards [hreal] with x hx
  exact Subtype.ext hx

/-- A uniformizer and an ordered right quantile reconstruct the input almost surely. -/
theorem uniformizer_quantile_inverse_ae
    (μ : Measure I) [IsProbabilityMeasure μ]
    (T : I × I → I) (q : I → I)
    (hT : Measurable T) (hq : Measurable q)
    (hTlaw : (μ.prod (volume : Measure I)).map T = volume)
    (hqlaw : (volume : Measure I).map q = μ)
    (horder : ∀ p : I × I, p.1 ≤ q (T p)) :
    (fun p => q (T p)) =ᵐ[μ.prod (volume : Measure I)] Prod.fst := by
  have hsame : (μ.prod (volume : Measure I)).map Prod.fst =
      (μ.prod (volume : Measure I)).map (fun p => q (T p)) := by
    change (μ.prod (volume : Measure I)).map Prod.fst =
      (μ.prod (volume : Measure I)).map (q ∘ T)
    rw [← Measure.map_map hq hT, hTlaw, hqlaw]
    simp
  exact (unitInterval_ae_eq_of_le_of_map_eq (μ.prod (volume : Measure I))
    Prod.fst (fun p => q (T p)) measurable_fst (hq.comp hT) horder hsame).symm

/-- Joint assembly from two one-dimensional uniformizers. The product auxiliary
randomness leaves the original dependence between the two input coordinates intact. -/
theorem exists_copula_lift_of_maps
    (μ : Measure Square) [IsProbabilityMeasure μ]
    (T₁ T₂ : I × I → I) (q₁ q₂ : I → I)
    (hT₁ : Measurable T₁) (hT₂ : Measurable T₂)
    (hq₁ : Measurable q₁) (hq₂ : Measurable q₂)
    (hT₁law : ((μ.map Prod.fst).prod (volume : Measure I)).map T₁ = volume)
    (hT₂law : ((μ.map Prod.snd).prod (volume : Measure I)).map T₂ = volume)
    (hq₁law : (volume : Measure I).map q₁ = μ.map Prod.fst)
    (hq₂law : (volume : Measure I).map q₂ = μ.map Prod.snd)
    (horder₁ : ∀ p : I × I, p.1 ≤ q₁ (T₁ p))
    (horder₂ : ∀ p : I × I, p.1 ≤ q₂ (T₂ p)) :
    ∃ ν : Measure Square, IsProbabilityMeasure ν ∧ HasUniformMarginals ν ∧
      ν.map (Prod.map q₁ q₂) = μ := by
  let ρ : Measure (Square × Square) :=
    μ.prod ((volume : Measure I).prod (volume : Measure I))
  let p₁ : Square × Square → I × I := Prod.map Prod.fst Prod.fst
  let p₂ : Square × Square → I × I := Prod.map Prod.snd Prod.snd
  have hp₁ : Measurable p₁ := measurable_fst.prodMap measurable_fst
  have hp₂ : Measurable p₂ := measurable_snd.prodMap measurable_snd
  have hp₁law : ρ.map p₁ = (μ.map Prod.fst).prod (volume : Measure I) := by
    dsimp [ρ, p₁]
    rw [← Measure.map_prod_map μ
      ((volume : Measure I).prod (volume : Measure I)) measurable_fst measurable_fst]
    simp
  have hp₂law : ρ.map p₂ = (μ.map Prod.snd).prod (volume : Measure I) := by
    dsimp [ρ, p₂]
    rw [← Measure.map_prod_map μ
      ((volume : Measure I).prod (volume : Measure I)) measurable_snd measurable_snd]
    simp
  let Φ : Square × Square → Square := fun p => (T₁ (p₁ p), T₂ (p₂ p))
  have hΦ : Measurable Φ := (hT₁.comp hp₁).prodMk (hT₂.comp hp₂)
  let ν : Measure Square := ρ.map Φ
  have hνprob : IsProbabilityMeasure ν := isProbabilityMeasure_map hΦ.aemeasurable
  have hν₁ : ν.map Prod.fst = (volume : Measure I) := by
    dsimp [ν]
    rw [Measure.map_map measurable_fst hΦ]
    change ρ.map (T₁ ∘ p₁) = volume
    rw [← Measure.map_map hT₁ hp₁, hp₁law, hT₁law]
  have hν₂ : ν.map Prod.snd = (volume : Measure I) := by
    dsimp [ν]
    rw [Measure.map_map measurable_snd hΦ]
    change ρ.map (T₂ ∘ p₂) = volume
    rw [← Measure.map_map hT₂ hp₂, hp₂law, hT₂law]
  letI : IsProbabilityMeasure (μ.map Prod.fst) :=
    isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure (μ.map Prod.snd) :=
    isProbabilityMeasure_map measurable_snd.aemeasurable
  have hi₁ := uniformizer_quantile_inverse_ae (μ.map Prod.fst) T₁ q₁
    hT₁ hq₁ hT₁law hq₁law horder₁
  have hi₂ := uniformizer_quantile_inverse_ae (μ.map Prod.snd) T₂ q₂
    hT₂ hq₂ hT₂law hq₂law horder₂
  have hi₁' : (fun p => q₁ (T₁ (p₁ p))) =ᵐ[ρ] (fun p => p.1.1) := by
    have hi : (fun p => q₁ (T₁ p)) =ᵐ[ρ.map p₁] Prod.fst := by
      rw [hp₁law]
      exact hi₁
    exact ae_eq_comp hp₁.aemeasurable hi
  have hi₂' : (fun p => q₂ (T₂ (p₂ p))) =ᵐ[ρ] (fun p => p.1.2) := by
    have hi : (fun p => q₂ (T₂ p)) =ᵐ[ρ.map p₂] Prod.fst := by
      rw [hp₂law]
      exact hi₂
    exact ae_eq_comp hp₂.aemeasurable hi
  have hinverse : (Prod.map q₁ q₂ ∘ Φ) =ᵐ[ρ] Prod.fst := by
    filter_upwards [hi₁', hi₂'] with p h₁ h₂
    exact Prod.ext h₁ h₂
  have hνmap : ν.map (Prod.map q₁ q₂) = μ := by
    dsimp [ν]
    rw [Measure.map_map (hq₁.prodMap hq₂) hΦ, Measure.map_congr hinverse]
    simp [ρ]
  exact ⟨ν, hνprob, ⟨hν₁, hν₂⟩, hνmap⟩

/-- The randomized CDF is uniform for every Borel probability measure on `I`. -/
theorem randomizedCDF_uniform (μ : Measure I) [IsProbabilityMeasure μ] :
    (μ.prod (volume : Measure I)).map (randomizedCDF μ) = (volume : Measure I) := by
  exact randomizedCDF_uniform_of_cuts μ (exists_rightQuantileCut μ)

/-- The constructed monotone right quantile has the prescribed distribution. -/
theorem rightQuantile_map_volume (μ : Measure I) [IsProbabilityMeasure μ] :
    (volume : Measure I).map (rightQuantile μ) = μ := by
  exact quantile_map_volume_of_lt_iff μ (rightQuantile μ)
    (measurable_rightQuantile μ) (rightQuantile_lt_iff μ)

/-- Every Borel probability measure on the square is the coordinatewise
monotone measurable image of a Borel probability measure with uniform marginals.
No continuity, atomlessness, support, or density hypothesis is imposed on `μ`. -/
theorem exists_copula_lift (μ : Measure Square) [IsProbabilityMeasure μ] :
    ∃ (ν : Measure Square) (q₁ q₂ : I → I),
      IsProbabilityMeasure ν ∧ HasUniformMarginals ν ∧
      Measurable q₁ ∧ Measurable q₂ ∧ Monotone q₁ ∧ Monotone q₂ ∧
      ν.map (Prod.map q₁ q₂) = μ := by
  let μ₁ : Measure I := μ.map Prod.fst
  let μ₂ : Measure I := μ.map Prod.snd
  letI : IsProbabilityMeasure μ₁ := isProbabilityMeasure_map measurable_fst.aemeasurable
  letI : IsProbabilityMeasure μ₂ := isProbabilityMeasure_map measurable_snd.aemeasurable
  obtain ⟨ν, hνprob, hνmarg, hνmap⟩ := exists_copula_lift_of_maps μ
    (randomizedCDF μ₁) (randomizedCDF μ₂) (rightQuantile μ₁) (rightQuantile μ₂)
    (measurable_randomizedCDF μ₁) (measurable_randomizedCDF μ₂)
    (measurable_rightQuantile μ₁) (measurable_rightQuantile μ₂)
    (randomizedCDF_uniform μ₁) (randomizedCDF_uniform μ₂)
    (rightQuantile_map_volume μ₁) (rightQuantile_map_volume μ₂)
    (le_rightQuantile_randomizedCDF μ₁) (le_rightQuantile_randomizedCDF μ₂)
  exact ⟨ν, rightQuantile μ₁, rightQuantile μ₂, hνprob, hνmarg,
    measurable_rightQuantile μ₁, measurable_rightQuantile μ₂,
    rightQuantile_mono μ₁, rightQuantile_mono μ₂, hνmap⟩

end Planar
