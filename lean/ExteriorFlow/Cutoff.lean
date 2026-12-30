-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Conclusion
public import ExteriorFlow.VortexGradient
public import ExteriorFlow.CutoffPoint
public import ExteriorFlow.CompactJac

/-! # Spatial gradient bound for the compact cutoff correction -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem cutoff_gradient {Ω : Region} {χ : Plane → ℝ} (ho : IsOpen Ω) (hχ : Cutoff Ω χ) :
    CutoffGradient Ω χ := by
  refine cutoff_gradient_bound ho hχ oseen_derivative_bound ?_
  intro t ht
  obtain ⟨h₁,h₂⟩ := smooth_cutoff_difference hχ t (by linarith)
  exact compact_weakJac h₁ h₂

end ExteriorFlow
