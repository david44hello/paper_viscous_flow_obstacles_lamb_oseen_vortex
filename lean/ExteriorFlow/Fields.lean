-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Exterior flow, finite energy and the printed convergence statement -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal
noncomputable section
namespace ExteriorFlow

theorem size_nonneg {E : Type} [NormedAddCommGroup E] (Ω : Region) (p : ℝ) (f : Plane → E) :
    0 ≤ size Ω p f := lpNorm_nonneg

end ExteriorFlow
