-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Decay of a spectral profile by the scalar heat formula -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem decay_from_squares {f : ℝ → ℝ} (hp : ∀ x : ℝ, 0 ≤ f x)
    (h : Tendsto (fun t => f t ^ 2) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  have hs : Tendsto (fun t => Real.sqrt (f t ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp h
  have heq : (fun t => Real.sqrt (f t ^ 2)) = f :=
    funext fun t => Real.sqrt_sq (hp t)
  rw [heq, Real.sqrt_zero] at hs
  exact hs

end ExteriorFlow
