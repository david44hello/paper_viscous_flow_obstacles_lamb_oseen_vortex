-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Statements

/-! # Stokes evolution, spectral calculus and dual forcing -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

/-- Energy-space consequences of the nonnegative injective self-adjoint
Stokes operator and its form-domain identity. The test attains the norm
of the part in the spectral band [0,λ], allowing the test zero. -/
structure StokesSpectral (Ω : Region) (S P : ℝ → Field → Field) : Prop where
  heat : StokesEvolution Ω S
  contraction : ∀ f, energySpace Ω f → ∀ t ≥ 0, size Ω 2 (S t f) ≤ size Ω 2 f
  decay : ∀ f, energySpace Ω f → Tendsto (fun t => size Ω 2 (S t f)) atTop (𝓝 0)
  split : ∀ f, formSpace Ω f → ∀ l > 0,
    let low := P l f
    energySpace Ω low ∧
    size Ω 2 f ^ 2 = size Ω 2 low ^ 2 + size Ω 2 (f-low) ^ 2 ∧
    l * size Ω 2 (f-low) ^ 2 ≤ size Ω 2 (grad Ω f) ^ 2 ∧
    ∃ φ, formSpace Ω φ ∧ size Ω 2 φ ≤ 1 ∧ size Ω 2 (grad Ω φ) ≤ Real.sqrt l ∧
      dotIntegral Ω f φ = size Ω 2 low

/-- Majorant of the stress in the duality estimate. -/
def stress (n y : ℝ → ℝ) (r : ℝ) : ℝ :=
  Real.sqrt (n r) * (Real.sqrt (y r) + 1 / weight r)

def envelope (n y : ℝ → ℝ) (K r : ℝ) : ℝ := K * stress n y r + K / (1+r)

/-- The test identity and its majorant still require the PDE argument.
The same statement can be tested at low spectral frequencies and against
a fixed field. -/
def DualDuhamel (Ω : Region) (v₀ : Field) (v : PathField)
    (S : ℝ → Field → Field) : Prop :=
  ∃ K : ℝ, 0 < K ∧ size Ω 2 v₀ ≤ K ∧ ∀ t > 0,
    IntervalIntegrable (stress (energy Ω v) (enstrophy Ω v)) volume 0 t ∧
    ∀ φ, formSpace Ω φ → ∃ g : ℝ → ℝ, IntervalIntegrable g volume 0 t ∧
      (∀ᵐ r ∂volume.restrict (Ioo 0 t), |g r| ≤
        envelope (energy Ω v) (enstrophy Ω v) K r * size Ω 2 (grad Ω φ)) ∧
      dotIntegral Ω (v t) φ = dotIntegral Ω (S t v₀) φ + ∫ r in (0:ℝ)..t, g r

end ExteriorFlow
