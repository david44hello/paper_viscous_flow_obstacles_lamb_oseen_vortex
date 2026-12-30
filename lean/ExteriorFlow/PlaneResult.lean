-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Transport
public import ExteriorFlow.GaussianMass
public import ExteriorFlow.GaussianTrace
public import ExteriorFlow.PerpSolenoidal
public import ExteriorFlow.Main

/-! # Identification of every limiting flow with the same point vortex -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem heat_trace : HeatTrace := by
  obtain ⟨hi,hm⟩ := gaussian_mass 1 zero_lt_one
  exact ⟨fun t ht => (gaussian_mass t ht).1, fun _ hφ => gaussian_trace hi hm hφ⟩

theorem rotated_tests : RotatedTests := fun _ hφ => perp_energy hφ

end ExteriorFlow
