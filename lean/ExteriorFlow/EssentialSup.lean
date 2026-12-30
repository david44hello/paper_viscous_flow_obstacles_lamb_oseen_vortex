-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Bounds by and on the essential supremum -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

theorem spatial_top_bound {Ω : Region} {u : Field} (hu : MemLp u ⊤ (volume.restrict Ω)) :
    ∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ lpNorm u ⊤ (volume.restrict Ω) := by
  have he : eLpNorm u ⊤ (volume.restrict Ω) =
      eLpNormEssSup u (volume.restrict Ω) := by
    exact eLpNorm_exponent_top hu.aestronglyMeasurable
  have hb : ∀ᵐ x ∂volume.restrict Ω,
      ‖u x‖ₑ ≤ eLpNorm u ⊤ (volume.restrict Ω) := by
    rw [he]
    unfold eLpNormEssSup
    apply ae_le_essSup
    exact ⟨⊤, Filter.Eventually.of_forall fun _ => le_top⟩
  have hfin : eLpNorm u ⊤ (volume.restrict Ω) ≠ ⊤ := by
    exact hu.eLpNorm_ne_top
  filter_upwards [hb] with x hx
  simpa [lpNorm, hu.aestronglyMeasurable] using
    ENNReal.toReal_mono hfin hx

theorem spatial_of_bound {Ω : Region} {u : Field} {K : ℝ} (hK : 0 ≤ K)
    (hu : MemLp u 2 (volume.restrict Ω)) (hb : ∀ᵐ x ∂volume.restrict Ω, ‖u x‖ ≤ K) :
    MemLp u ⊤ (volume.restrict Ω) ∧ lpNorm u ⊤ (volume.restrict Ω) ≤ K := by
  have he : eLpNorm u ⊤ (volume.restrict Ω) =
      eLpNormEssSup u (volume.restrict Ω) := by
    exact eLpNorm_exponent_top hu.aestronglyMeasurable
  have hle : eLpNorm u ⊤ (volume.restrict Ω) ≤ ENNReal.ofReal K := by
    rw [he]
    exact eLpNormEssSup_le_of_ae_bound hb
  constructor
  · exact memLp_top_of_bound hu.aestronglyMeasurable K hb
  · have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rw [ENNReal.toReal_ofReal hK] at hr
    simpa [lpNorm, hu.aestronglyMeasurable] using hr

end ExteriorFlow
