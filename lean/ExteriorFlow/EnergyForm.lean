-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # A variational energy identity in the divergence-free energy space -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

def nsTensor (Ω : Region) (u : PathField) (t : ℝ) : Plane → Matrix2 :=
  quadratic (u t) - grad Ω (u t)

end ExteriorFlow
