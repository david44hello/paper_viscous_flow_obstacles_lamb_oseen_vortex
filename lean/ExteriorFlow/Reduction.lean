-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.StrongLift
public import ExteriorFlow.ChainProof
public import ExteriorFlow.Modulus
public import ExteriorFlow.FrozenPath
public import ExteriorFlow.Source
public import ExteriorFlow.Heat
public import ExteriorFlow.FrozenLaw
public import ExteriorFlow.LimitTheorem
public import ExteriorFlow.SmoothPoint
public import ExteriorFlow.StreamIntegral

/-! # Separating outside results from the remaining analytic steps -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v₀ : Field}
    {S P : ℝ → Field → Field}

theorem ladyzhenskaya_of_interpolation (h : Interpolation Ω) : Ladyzhenskaya Ω := by
  obtain ⟨K,hK,hg⟩ := h 4 (by norm_num)
  refine ⟨K^2, by positivity, ?_⟩
  intro u hu
  obtain ⟨hm,he⟩ := hg u hu
  have hm' : MemLp u 4 (volume.restrict Ω) := by norm_num at hm; exact hm
  refine ⟨hm',?_⟩
  rw [show (2:ℝ)/4 = 1/2 by norm_num, show (1:ℝ)-1/2 = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at he
  refine (pow_le_pow_left₀ (size_nonneg _ _ _) he 2).trans ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (size_nonneg _ _ _),
    Real.sq_sqrt (size_nonneg _ _ _),mul_assoc]

theorem exterior_inputs (ho : Exterior Ω) (hχ : Cutoff Ω χ) (hf : energySpace Ω v₀)
    (hgm : GallayMaekawa Ω χ α) (hds : DanShibata Ω S)
    (hc₀ : StokesCalculus Ω S P)
    (hi : Interpolation Ω) (her : EnergyRule Ω) (hbp : TransportByParts Ω)
    (hstat : StationaryBackground Ω χ) (hR : RemainderData Ω χ)
    (hloc : StokesInterior Ω) :
    ExteriorInputs Ω χ α v₀ S P := by
  obtain ⟨hpert,A,hA⟩ := hgm
  have hheat := background_heat hχ
  have hsup := supremum_from_heat hds hc₀
  have hs := stokes_resolution ho.isOpen hc₀
  have htesting := spectral_testing hc₀
  have hL := ladyzhenskaya_of_interpolation hi
  have he := energy_existence_of_convective ho.isOpen hχ hA hstat hbp hL hpert
  have hdiff : DifferenceEstimates Ω χ α v₀ := difference_estimates ho.isOpen hχ hA hbp her hL
  have hregAll := regularization_from_linear ho.isOpen hχ hf he hdiff hA hstat hR hL hbp hloc hsup (stokes_chain_rule Ω)
  have hload (v a : PathField) (hv : Solution Ω χ α v₀ v) (hreg : PositiveTime Ω v a) :=
    estimates_of_source hv hA hreg.strong.1 (ladyzhenskaya_of_interpolation hi)
      (source_from_linear ho.isOpen hχ hA (ladyzhenskaya_of_interpolation hi) hv hreg.strong
        hs.heat hstat hheat htesting hR)
  have htime (v : PathField) (hv : Solution Ω χ α v₀ v) (hb : Bounded Ω v) : TimeControl Ω v := by
    obtain ⟨a,hreg⟩ := hregAll _ hv
    exact time_control_of_source hA hreg.strong.1 (ladyzhenskaya_of_interpolation hi) hb
      (source_from_linear ho.isOpen hχ hA (ladyzhenskaya_of_interpolation hi) hv hreg.strong
        hs.heat hstat hheat htesting hR)
  have hex : EnergyExistence Ω χ α := fun u hu => (he u hu).imp (fun _ h => h.1)
  exact ⟨hex,hs,hi,hregAll,hdiff,
    fun _ _ hv _ => frozen_test_of_identity ho.isOpen hχ hv hA
      (frozen_identity ho.isOpen hχ hA hstat hL hbp her hv),
    fun v a hv hreg => (hload v a hv hreg).1, fun v a hv hreg => (hload v a hv hreg).2,
    htime,cutoff_gradient ho.isOpen hχ⟩

/-- Lemma 2.2 for an energy solution on a smooth exterior domain with the
stated cutoff. Assume the vortex estimates, interpolation, the linear energy
rule, transport integration by parts, solenoidality of the cutoff vortex and
cancellation of its convective term. -/
theorem two_time_energy {v : PathField}
    (ho : Exterior Ω) (hχ : Cutoff Ω χ) (hv : Solution Ω χ α v₀ v)
    {A : ℝ} (ha : VortexEstimates Ω χ A) (hi : Interpolation Ω)
    (her : EnergyRule Ω) (hbp : TransportByParts Ω) (hstat : StationaryBackground Ω χ) :
    TwoTime Ω v :=
  two_time_of_frozen (solution_profiles hv)
    (frozen_test_of_identity ho.isOpen hχ hv ha
      (frozen_identity ho.isOpen hχ ha hstat (ladyzhenskaya_of_interpolation hi) hbp her hv))

theorem compact_streams : StreamPotential := by
  intro ψ hp
  obtain ⟨Φ,hΦ,he⟩ := stream_primitive hp
  exact compact_stream_of_smooth hp hΦ he

/-- All numbered conclusions from the listed analytic hypotheses. Linear
Stokes regularity, plane estimates and rescaling assumptions are explicit. -/
theorem conditional_results (ho : Exterior Ω) (hχ : Cutoff Ω χ) (hf : energySpace Ω v₀)
    (hgm : GallayMaekawa Ω χ α) (hds : DanShibata Ω S) (hggl : GallagherGallayLions)
    (hc₀ : StokesCalculus Ω S P) (hi : Interpolation Ω)
    (her : EnergyRule Ω) (hbp : TransportByParts Ω) (hstat : StationaryBackground Ω χ)
    (hh : HodgeTheory) (hR : RemainderData Ω χ)
    (hloc : StokesInterior Ω) (hd : DenseStreams)
    (hball : BallInterpolation) (hsp : SpatialRellich)
    (hi₀ : Interpolation univ) (hp : PlaneByParts) (hlin : GaussianOperators) :
    WellPosed Ω χ α v₀ ∧ PlaneUniqueness ∧
      (∀ v, Solution Ω χ α v₀ v → ∃ a, EnergyConclusions Ω v₀ v a S ∧ FourthDecay Ω v) ∧
      MainClaim Ω χ α v₀ := by
  have he := exterior_inputs ho hχ hf hgm hds hc₀ hi her hbp hstat hR hloc
  obtain ⟨_,A,hA⟩ := hgm
  have hr : RescalingInputs Ω χ α v₀ S := rescaling_inputs ho.isOpen hχ hA
    (ladyzhenskaya_of_interpolation hi) (ladyzhenskaya_of_interpolation hi₀)
    hd compact_streams hball hsp
  have hu := whole_plane hi₀ hp hlin hd hh hggl
  refine ⟨well_posed_of_tests hf he.existence he.regularization he.comparison, hu,
    ?_, main_of_plane ho hχ hf he hr hu⟩
  intro v hv
  obtain ⟨a,hreg⟩ := he.regularization v hv
  have h := profile_results hf he hv hreg
  exact ⟨a,h,decay_from_plane ho.isOpen he hr hu hv h⟩

end ExteriorFlow
