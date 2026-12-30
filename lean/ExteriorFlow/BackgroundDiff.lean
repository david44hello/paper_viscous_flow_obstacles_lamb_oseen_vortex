-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Forcing
public import ExteriorFlow.LinearStokes

/-! # Weak linear heat identity for the smooth truncated field from a time derivative -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem background_heat_of_deriv {Ω : Region} {χ : Plane → ℝ}
    (h : ∀ φ, test Ω φ → ∀ t ≥ 0, HasDerivAt
      (fun r => dotIntegral Ω (truncated χ r) φ)
      (-(dotIntegral Ω (jac (truncated χ t)) (jac φ) + dotIntegral Ω (remainder χ t) φ)) t)
    (hc : ∀ φ, test Ω φ → ContinuousOn
      (fun r => dotIntegral Ω (jac (truncated χ r)) (jac φ) + dotIntegral Ω (remainder χ r) φ)
      (Ici 0)) : BackgroundHeat Ω χ := by
  intro φ hφ s hs t hst
  let rhs := fun r => dotIntegral Ω (jac (truncated χ r)) (jac φ) +
    dotIntegral Ω (remainder χ r) φ
  have hsub : uIcc s t ⊆ Ici (0 : ℝ) := by
    rw [uIcc_of_le hst]
    intro r hr
    exact hs.trans hr.1
  have hi : IntervalIntegrable rhs volume s t := by
    apply ContinuousOn.intervalIntegrable
    exact (hc φ hφ).mono hsub
  have hd : ∀ r ∈ uIcc s t, HasDerivAt
      (fun r => dotIntegral Ω (truncated χ r) φ) (-rhs r) r := by
    intro r hr
    exact h φ hφ r (hsub hr)
  have hneg : IntervalIntegrable (fun r => -rhs r) volume s t := hi.neg
  refine ⟨hi, ?_⟩
  calc
    dotIntegral Ω (truncated χ t) φ - dotIntegral Ω (truncated χ s) φ =
        ∫ r in s..t, -rhs r :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hneg).symm
    _ = -(∫ r in s..t, rhs r) := by
      rw [intervalIntegral.integral_neg]

end ExteriorFlow
