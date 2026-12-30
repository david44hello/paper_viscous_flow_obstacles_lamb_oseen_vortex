-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane

/-! # Distance between two scalar representatives in Lp -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ENNReal

theorem scalar_lp_dist {q : ℝ≥0∞} [Fact (1 ≤ q)] {u w : Plane → ℝ}
    (hu : MemLp u q volume) (hw : MemLp w q volume) :
    dist (inLpReal q u) (inLpReal q w) = lpNorm (u-w) q volume := by
  unfold inLpReal
  rw [dite_eq_left hu, dite_eq_left hw, dist_eq_norm, ← MemLp.toLp_sub, Lp.norm_toLp]
  simp [lpNorm]

end ExteriorFlow
