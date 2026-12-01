import Planar.MeasureTransfer
import Mathlib.Topology.Order.IsLUB

/-!
# Rectangle endpoints

Closed initial-rectangle bounds control products of all measurable lower
sets.  Increasing closed rectangles preserve the estimate by continuity of
finite measures.  This handles atoms and all endpoint choices.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped unitInterval
namespace Planar

theorem lowerSet_eq_initial {s : Set I} (hs : IsLowerSet s) (hne : s.Nonempty) :
    ∃ a : ℝ, s = {x : I | (x : ℝ) ≤ a} ∨ s = {x : I | (x : ℝ) < a} := by
  let A : Set ℝ := Subtype.val '' s
  let a : ℝ := sSup A
  have hA : A.Nonempty := hne.image Subtype.val
  have hbd : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact x.property.2
  have hupper (x : I) (hx : x ∈ s) : (x : ℝ) ≤ a :=
    le_csSup hbd ⟨x, hx, rfl⟩
  by_cases ha : ∃ z ∈ s, (z : ℝ) = a
  · obtain ⟨z, hzs, hza⟩ := ha
    refine ⟨a, Or.inl ?_⟩
    ext x
    constructor
    · exact hupper x
    · intro hx
      have hxz : x ≤ z := by change (x : ℝ) ≤ (z : ℝ); rwa [hza]
      exact hs hxz hzs
  · refine ⟨a, Or.inr ?_⟩
    ext x
    constructor
    · intro hx
      apply lt_of_le_of_ne (hupper x hx)
      intro heq
      exact ha ⟨x, hx, heq⟩
    · intro hx
      obtain ⟨y, hy, hxy⟩ := (lt_csSup_iff hbd hA).mp hx
      obtain ⟨z, hz, rfl⟩ := hy
      exact hs (show x ≤ z from le_of_lt hxy) hz

/-- A lower set in the unit interval is an increasing union of closed real cuts. -/
theorem lowerSet_cut_sequence {s : Set I} (hs : IsLowerSet s) :
    ∃ u : ℕ → ℝ, Monotone u ∧
      s = ⋃ n, {x : I | (x : ℝ) ≤ u n} := by
  by_cases hne : s.Nonempty
  swap
  · have hs0 : s = ∅ := not_nonempty_iff_eq_empty.mp hne
    refine ⟨fun _ => -1, monotone_const, ?_⟩
    rw [hs0]
    simp only [iUnion_const]
    ext x
    simp only [mem_empty_iff_false, mem_setOf_eq, false_iff]
    have hx := x.property.1
    linarith
  obtain ⟨a, heq | heq⟩ := lowerSet_eq_initial hs hne
  · refine ⟨fun _ => a, monotone_const, ?_⟩
    simpa only [iUnion_const] using heq
  · obtain ⟨u, humono, hult, hutendsto⟩ := exists_seq_strictMono_tendsto a
    refine ⟨u, humono.monotone, ?_⟩
    have hu := iUnion_Iic_eq_Iio_of_lt_of_tendsto hult hutendsto
    rw [heq]
    ext x
    simp only [mem_iUnion, mem_setOf_eq]
    have hm : (x : ℝ) ∈ Iio a ↔ (x : ℝ) ∈ ⋃ n, Iic (u n) := by rw [hu]
    simpa only [mem_Iio, mem_iUnion, mem_Iic] using hm

/-- No loss is incurred when passing from closed prefixes to arbitrary lower
sets, even when either measure has atoms. -/
theorem closedStarBound_lowerStarBound {μ ν : Measure Square}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {C : ℝ}
    (h : ClosedStarBound μ ν C) : LowerStarBound μ ν C := by
  intro s t _hs _ht hsl htl
  obtain ⟨u, humono, hsu⟩ := lowerSet_cut_sequence hsl
  obtain ⟨v, hvmono, htv⟩ := lowerSet_cut_sequence htl
  let B : ℕ → Set Square := fun n => lowerBox (u n) (v n)
  have hBmono : Monotone B := by
    intro m n hmn p hp
    exact ⟨hp.1.trans (humono hmn), hp.2.trans (hvmono hmn)⟩
  have hUnion : (⋃ n, B n) = s ×ˢ t := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      constructor
      · rw [hsu]
        exact mem_iUnion.mpr ⟨n, hn.1⟩
      · rw [htv]
        exact mem_iUnion.mpr ⟨n, hn.2⟩
    · intro hp
      rw [hsu] at hp
      obtain ⟨m, hm⟩ := mem_iUnion.mp hp.1
      have hpt := hp.2
      rw [htv] at hpt
      obtain ⟨n, hn⟩ := mem_iUnion.mp hpt
      apply mem_iUnion.mpr
      refine ⟨max m n, ?_⟩
      exact ⟨hm.trans (humono (Nat.le_max_left m n)),
        hn.trans (hvmono (Nat.le_max_right m n))⟩
  have hμ : Tendsto (fun n => μ.real (B n)) atTop (𝓝 (μ.real (s ×ˢ t))) := by
    have hm := tendsto_measure_iUnion_atTop (μ := μ) hBmono
    rw [hUnion] at hm
    exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp hm
  have hν : Tendsto (fun n => ν.real (B n)) atTop (𝓝 (ν.real (s ×ˢ t))) := by
    have hm := tendsto_measure_iUnion_atTop (μ := ν) hBmono
    rw [hUnion] at hm
    exact (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp hm
  have hlim := (hμ.sub hν).abs
  apply le_of_tendsto hlim
  exact Filter.Eventually.of_forall (fun n => h (u n) (v n))

end Planar
