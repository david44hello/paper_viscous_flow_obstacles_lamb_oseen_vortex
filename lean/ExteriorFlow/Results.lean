-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Reduction
public import ExteriorFlow.TimeSolenoidal

/-! # The exterior-domain conclusions with their analytic hypotheses -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v₀ : Field} {S P : ℝ → Field → Field}

/-- Propositions 2.1 and 3.1 and Lemmas 2.3 and 3.2. For the exterior domain,
cutoff and finite-energy solenoidal data, assume Gallay–Maekawa existence
with positive-time form continuity, finite dissipation on compact time
intervals and the vortex bounds, Dan–Shibata smoothing, Stokes calculus
including variation of constants, interior linear regularity,
interpolation, energy testing, transport integration by parts,
the solenoidal background with pressure cancellation and the remainder bounds.
The same Stokes image gives regularity and smoothing for each solution. -/
theorem positive_and_energy (ho : Exterior Ω) (hχ : Cutoff Ω χ) (hf : energySpace Ω v₀)
    (hgm : GallayMaekawa Ω χ α) (hds : DanShibata Ω S)
    (hc₀ : StokesCalculus Ω S P) (hi : Interpolation Ω)
    (her : EnergyRule Ω) (hbp : TransportByParts Ω) (hstat : StationaryBackground Ω χ)
    (hR : RemainderData Ω χ) (hloc : StokesInterior Ω) :
    WellPosed Ω χ α v₀ ∧ ∀ v, Solution Ω χ α v₀ v →
      ∃ a, StrongRegularity Ω v a ∧ Smoothed Ω v a ∧ Bounded Ω v ∧ LowFrequency Ω v₀ v S := by
  have he := exterior_inputs ho hχ hf hgm hds hc₀ hi her hbp hstat hR hloc
  refine ⟨well_posed_of_tests hf he.existence he.regularization he.comparison,?_⟩
  intro v hv
  obtain ⟨a,hreg⟩ := he.regularization v hv
  have h := profile_results hf he hv hreg
  exact ⟨a,h.regular,h.smoothing,h.bounded,h.low⟩

/-- Theorem 1.1 and Proposition 5.1 for arbitrary circulation and solenoidal
finite-energy data in a smooth exterior domain. Assume the cutoff conditions,
Gallay–Maekawa existence with form continuity, finite dissipation on compact
time intervals and vortex bounds, Dan–Shibata smoothing, Stokes evolution,
spectral identities, variation of constants, linear interior regularity,
the linear energy rule, solenoidal background and remainder properties,
pressure cancellation, interpolation and integration by parts on the domain
and the plane, Gaussian bounds and heat formulas, divergence and curl
identities, the mean value property, density of rotated tests, point-vortex
uniqueness, interpolation on balls and spatial compactness. -/
theorem convergence_and_decay (ho : Exterior Ω) (hχ : Cutoff Ω χ) (hf : energySpace Ω v₀)
    (hgm : GallayMaekawa Ω χ α) (hds : DanShibata Ω S) (hggl : GallagherGallayLions)
    (hc₀ : StokesCalculus Ω S P) (hi : Interpolation Ω)
    (her : EnergyRule Ω) (hbp : TransportByParts Ω) (hstat : StationaryBackground Ω χ)
    (hh : HodgeTheory) (hR : RemainderData Ω χ)
    (hloc : StokesInterior Ω) (hd : DenseStreams)
    (hball : BallInterpolation) (hsp : SpatialRellich)
    (hi₀ : Interpolation univ) (hp : PlaneByParts) (hlin : GaussianOperators) :
    MainClaim Ω χ α v₀ ∧ ∀ v, Solution Ω χ α v₀ v → FourthDecay Ω v := by
  obtain ⟨_,_,he,hm⟩ := conditional_results ho hχ hf hgm hds hggl hc₀ hi her hbp hstat hh
    hR hloc hd hball hsp hi₀ hp hlin
  exact ⟨hm,fun _ hv => (he _ hv).choose_spec.2⟩

end ExteriorFlow
