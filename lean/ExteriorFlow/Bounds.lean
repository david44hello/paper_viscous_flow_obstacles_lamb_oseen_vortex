-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Two-time and spectral estimates for the energy -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

/-- Hypotheses of the bounded-energy argument in physical time.
Here n is squared velocity norm and y is squared gradient norm. -/
structure Profiles (n y : ℝ → ℝ) : Prop where
  nonneg : ∀ t ≥ 0, 0 ≤ n t
  grad_nonneg : ∀ t ≥ 0, 0 ≤ y t
  continuous : ContinuousOn n (Ici 0)
  locally_integrable : ∀ t ≥ 0, IntervalIntegrable y volume 0 t

def SplitBound (n y : ℝ → ℝ) (B : ℝ) : Prop :=
  ∀ t > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
    n t ≤ (1+t) * y t / ρ^2 + B + B * ρ^2 * past n t * (1 + diss y t)

def UniformEnergy (n : ℝ → ℝ) : Prop := ∃ N : ℝ, 0 < N ∧ ∀ t ≥ 0, n t ≤ N

structure RegularProfiles (n y z : ℝ → ℝ) : Prop extends Profiles n y where
  stokes_nonneg : ∀ t ≥ 0, 0 ≤ z t
  stokes_int : ∀ s > 0, ∀ t ≥ s, IntervalIntegrable z volume s t
  grad_ac : ∀ s > 0, ∀ t ≥ s, AbsolutelyContinuousOnInterval y s t
  pairing : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), y r ^ 2 ≤ n r * z r

end ExteriorFlow
