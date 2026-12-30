-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Mass
public import ExteriorFlow.Trace
public import ExteriorFlow.WeakTraceLimit
public import ExteriorFlow.Limits
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.BallBounds
public import ExteriorFlow.BallAveraging
public import ExteriorFlow.Scaling
public import ExteriorFlow.ChangeVariables
public import ExteriorFlow.TransportGradient
public import ExteriorFlow.NoSlip
public import ExteriorFlow.FormSub
public import ExteriorFlow.CompactJac
public import ExteriorFlow.TestForm
public import ExteriorFlow.FixedTests
public import ExteriorFlow.CurlTrace
public import ExteriorFlow.PerpSolenoidal
public import ExteriorFlow.PerpAdmissible
public import ExteriorFlow.PointCut

/-! # A radial cutoff for the spatial tests -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem bump_exists : ∃ η : Plane → ℝ, innerBump η := by
  let b : ContDiffBump (0 : Plane) := ⟨1, 2, by norm_num, by norm_num⟩
  refine ⟨(b : Plane → ℝ), ⟨b.contDiff, b.hasCompactSupport, Set.subset_univ _⟩,
    ?_, ?_⟩
  · intro x hx
    have hmem : x ∈ Metric.closedBall (0 : Plane) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx
    exact b.one_of_mem_closedBall hmem
  · intro x hx
    by_contra hne
    have hmem : x ∈ Function.support (b : Plane → ℝ) := hne
    rw [b.support_eq, Metric.mem_ball, dist_zero_right] at hmem
    exact (not_lt_of_ge hx) hmem

end ExteriorFlow
