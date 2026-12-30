-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.VortexBound
public import ExteriorFlow.GradientCorrection
public import ExteriorFlow.FormSub

/-! # Scalar multiplication preserves the energy and form spaces -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem scalar_energy {Ω : Region} {v : Field} (hv : energySpace Ω v) (c : ℝ) :
    energySpace Ω (c • v) := by
  refine ⟨hv.1.const_smul c, ?_⟩
  intro φ hφ
  change (∫ x in Ω, ∑ i, (c * v x i) * partialAt i φ x) = 0
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [integral_const_mul, hv.2 φ hφ, mul_zero]

theorem scalar_form {Ω : Region} (ho : IsOpen Ω) {v : Field} (hv : formSpace Ω v) (c : ℝ) :
    formSpace Ω (c • v) := by
  have hG := weakJac_const_smul (grad_of_exists hv.2.1) c
  have hex : ∃ G, weakJac Ω (c • v) G := ⟨_, hG⟩
  have heq := weakJac_unique ho hG (grad_of_exists hex)
  refine ⟨scalar_energy hv.1 c, hex, ?_⟩
  have hzero := weakJac_const_smul hv.2.2 c
  have hu : Ω.indicator (c • v) = c • Ω.indicator v := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  have hgrad : c • Ω.indicator (grad Ω v) =ᵐ[volume.restrict (univ : Region)]
      Ω.indicator (grad Ω (c • v)) := by
    rw [Measure.restrict_univ]
    have h : ∀ᵐ x ∂(volume : Measure Plane), x ∈ Ω →
        (c • grad Ω v) x = grad Ω (c • v) x := by
      rw [← ae_restrict_iff' ho.measurableSet]
      exact heq
    filter_upwards [h] with x hx
    by_cases hmem : x ∈ Ω
    · simpa only [Pi.smul_apply, Set.indicator_of_mem hmem] using hx hmem
    · simp [hmem]
  rw [hu]
  refine ⟨(memLp_congr_ae hgrad).mp hzero.1, ?_⟩
  intro φ hφ i j
  rw [hzero.2 φ hφ i j]
  apply congrArg (fun y : ℝ => -y)
  apply integral_congr_ae
  filter_upwards [hgrad] with x hx
  rw [hx]

end ExteriorFlow
