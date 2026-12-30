-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.LinearPlane

/-! # Linear convolution operators used in the whole-plane argument -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

def InitialConvolution (β : ℝ) (W : Vorticity) : Prop :=
  ∀ t > 0, ∀ x : Plane,
    Tendsto (fun s => heatAction (t-s) (W s) x) (𝓝[>] 0) (𝓝 (β * gaussian t x))

end ExteriorFlow
