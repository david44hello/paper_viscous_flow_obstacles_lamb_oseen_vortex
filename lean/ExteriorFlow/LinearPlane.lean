-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.TimePowers
public import ExteriorFlow.Hodge

/-! # Heat flow of an arbitrary scalar with a vector flux in the plane -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

def physicalFlux (W : Vorticity) (U : PathField) (t : ℝ) (x : Plane) := W t x • U t x

end ExteriorFlow
