-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Definitions

/-! # Time averages and weighted dissipation -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

/-- The exponentially weighted past energy, in physical time. -/
def past (n : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..t, n r / weight r) / weight t

/-- The exponentially weighted past scaled dissipation, in physical time. -/
def diss (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ r in (0 : ℝ)..t, weight r * y r) / weight t

/-- A differential inequality for almost every interior point of a time interval. -/
def AEBound (f g : ℝ → ℝ) (s t : ℝ) : Prop :=
  ∀ᵐ r ∂volume.restrict (Ioo s t), deriv f r ≤ g r

end ExteriorFlow
