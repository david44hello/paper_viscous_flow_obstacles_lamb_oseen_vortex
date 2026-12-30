-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower

/-! # Vorticity and the point-vortex uniqueness input -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

def totalCurl (β : ℝ) (V : PathField) (t : ℝ) (x : Plane) : ℝ :=
  β * gaussian t x + curl (V t) x

def coreIntegral (a b t : ℝ) : ℝ := ∫ r in (0:ℝ)..t, (t-r)^a * r^b

end ExteriorFlow
