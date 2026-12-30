-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.Forcing

/-! # Quadratic expansion of the total velocity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem nonlinear_flux_identity (χ : Plane → ℝ) (α : ℝ) (v : PathField) (r : ℝ) :
    flux χ α v r = quadratic (velocity χ α v r) - quadratic (α • truncated χ r) := by
  funext x
  ext ij
  let u := truncated χ r x
  let w := v r x
  change w ij.1 * w ij.2 + α * (u ij.1 * w ij.2 + w ij.1 * u ij.2) =
    (α * u ij.1 + w ij.1) * (α * u ij.2 + w ij.2) -
      (α * u ij.1) * (α * u ij.2)
  ring

theorem angular_scale (χ : Plane → ℝ) (α r : ℝ) :
    quadratic (α • truncated χ r) = α^2 • quadratic (truncated χ r) := by
  funext x
  ext ij
  let u := truncated χ r x
  change (α * u ij.1) * (α * u ij.2) = α^2 * (u ij.1 * u ij.2)
  ring

end ExteriorFlow
