-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.LocalStokes

/-! # Linear regularity between two strictly positive times -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

def GMExistence (Ω : Region) (χ : Plane → ℝ) (α : ℝ) : Prop :=
  ∀ v₀, energySpace Ω v₀ → ∃ v, Solution Ω χ α v₀ v ∧ FormContinuous Ω v

end ExteriorFlow
