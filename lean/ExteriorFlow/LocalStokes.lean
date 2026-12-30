-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.LinearStokes

/-! # Strong paths and the abstract Stokes chain rule -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

/-- The Hilbert-space chain rule for the quadratic form of the operator. -/
def StokesChain (Ω : Region) : Prop :=
  ∀ v a w s t, s < t → StrongOn Ω v a w s t →
    AbsolutelyContinuousOnInterval (enstrophy Ω v) s t ∧
    ∀ᵐ r ∂volume.restrict (Ioo s t),
      deriv (enstrophy Ω v) r / 2 = inner ℝ (w r) (inL2 Ω (a r))

end ExteriorFlow
