-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Forcing
public import ExteriorFlow.LinearStokes
public import ExteriorFlow.LocalStokes
public import ExteriorFlow.StrongLinear
public import ExteriorFlow.Stress
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing

/-! # Testing transport against fourth power fields -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem advection_four {Ω : Region} {d u : Field} {J : Plane → Matrix2}
    (hd : MemLp d 4 (volume.restrict Ω)) (hu : MemLp u 4 (volume.restrict Ω))
    (hj : MemLp J 2 (volume.restrict Ω)) :
    |advectionTest Ω d u J| ≤ size Ω 4 d * size Ω 4 u * size Ω 2 J := by
  let : ENNReal.HolderTriple 4 4 2 := four_four
  obtain ⟨hm, hb⟩ := tensor_estimate hd hu
  unfold advectionTest
  refine (pairing_bound hm hj).trans
    (mul_le_mul_of_nonneg_right ?_ (size_nonneg Ω 2 J))
  simpa only [size,show ENNReal.ofReal (2:ℝ) = 2 by norm_num,
    show ENNReal.ofReal (4:ℝ) = 4 by norm_num] using hb

end ExteriorFlow
