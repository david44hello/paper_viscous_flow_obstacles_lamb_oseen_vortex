-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.Stokes
public import ExteriorFlow.Forcing

/-! # The linear Stokes equation tested against a backward heat orbit -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

/-- Linear semigroup estimates and the weak variation of constants identity.
The source is arbitrary here, with no nonlinear equation or vortex. -/
structure HeatTesting (Ω : Region) (S : ℝ → Field → Field) : Prop where
  smooth : ∀ f, energySpace Ω f → ∀ t > 0, formSpace Ω (S t f) ∧
    size Ω 2 (grad Ω (S t f)) ≤ size Ω 2 f / Real.sqrt t
  form : ∀ f, formSpace Ω f → ∀ t > 0, size Ω 2 (grad Ω (S t f)) ≤ size Ω 2 (grad Ω f)
  short : ∀ f, formSpace Ω f → ∀ t > 0,
    size Ω 2 (S t f - f) ≤ Real.sqrt t * size Ω 2 (grad Ω f)
  formula : ∀ v F g, EnergyPath Ω v → SquareControl Ω F →
    (∀ t ≥ 0, energySpace Ω (g t)) →
    (∀ T > 0, ∃ K : ℝ, ∀ t ∈ Icc 0 T, size Ω 2 (g t) ≤ K) →
    LinearEquation Ω v F g → ∀ s ≥ 0, ∀ t > s, ∀ φ, formSpace Ω φ →
      IntervalIntegrable (backwardTest Ω S F g t φ) volume s t ∧
      dotIntegral Ω (v t) φ = dotIntegral Ω (S (t-s) (v s)) φ +
        ∫ r in s..t, backwardTest Ω S F g t φ r

/-- The linear equation of the truncated field. -/
def BackgroundHeat (Ω : Region) (χ : Plane → ℝ) : Prop :=
  ∀ φ, test Ω φ → ∀ s ≥ 0, ∀ t ≥ s,
    let rhs := fun r => dotIntegral Ω (jac (truncated χ r)) (jac φ) +
      dotIntegral Ω (remainder χ r) φ
    IntervalIntegrable rhs volume s t ∧
    dotIntegral Ω (truncated χ t) φ - dotIntegral Ω (truncated χ s) φ =
      -(∫ r in s..t, rhs r)

end ExteriorFlow
