-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.Forcing

/-! # Square control for the spatial gradient of a time-independent background -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem constant_square_control {Ω : Region} (G : Plane → Matrix2)
    (hG : MemLp G 2 (volume.restrict Ω)) :
    SquareControl Ω (fun _ => G) := by
  intro S _
  refine ⟨fun _ => size Ω 2 G ^ 2, ?_, ?_⟩
  · exact continuous_const.intervalIntegrable _ _
  · exact Filter.Eventually.of_forall (fun _ => ⟨hG, le_rfl⟩)

theorem background_square {Ω : Region} {χ : Plane → ℝ} {α A T : ℝ}
    (hT : 0 ≤ T) (hA : VortexEstimates Ω χ A) :
    SquareControl Ω (fun _ => α • jac (truncated χ T)) := by
  exact constant_square_control (α • jac (truncated χ T))
    ((hA.gradient T hT).1.const_smul α)

theorem constant_driven (Ω : Region) (b : Field) :
    Driven Ω (fun _ => b) 0 := by
  intro φ _ s _ t _
  constructor
  · change IntervalIntegrable
      (fun _ : ℝ => dotIntegral Ω (0 : Plane → Matrix2) (jac φ)) volume s t
    exact continuous_const.intervalIntegrable _ _
  · simp [dotIntegral]

theorem constant_zero_control (Ω : Region) : SquareControl Ω 0 := by
  exact constant_square_control (Ω := Ω) (0 : Plane → Matrix2) (by simp)

end ExteriorFlow
