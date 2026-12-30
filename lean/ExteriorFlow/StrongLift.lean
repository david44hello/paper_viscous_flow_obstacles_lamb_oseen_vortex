-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Convective
public import ExteriorFlow.GMTransfer
public import ExteriorFlow.LocalFourBounds
public import ExteriorFlow.FirstForce
public import ExteriorFlow.InteriorTest
public import ExteriorFlow.TestStress

/-! # From the energy solution to the positive-time Stokes estimate -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field}

theorem gm_form (ho : IsOpen Ω) (hf : energySpace Ω v₀) (he : GMExistence Ω χ α)
    (hd : DifferenceEstimates Ω χ α v₀) {v : PathField} (hv : Solution Ω χ α v₀ v) :
    FormContinuous Ω v := by
  obtain ⟨w,hw,hc⟩ := he v₀ hf
  have heq := uniqueness_of_test hv hw (hd v w hv hw)
  exact transfer_form_continuity ho hv.finite heq hc

theorem regularization_from_linear (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (hf : energySpace Ω v₀)
    (hgm : GMExistence Ω χ α) (hd : DifferenceEstimates Ω χ α v₀)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hR : RemainderData Ω χ) (hl : Ladyzhenskaya Ω) (hbp : TransportByParts Ω)
    (hi : StokesInterior Ω) (hsup : SupremumEstimate Ω) (hc : StokesChain Ω) :
    Regularization Ω χ α v₀ := by
  intro v hv
  obtain ⟨B,hB,hR⟩ := hR
  have hA := ha.positive
  have hx := hv.noSlip.mono fun _ h => h.1
  have hp : EnergyPath Ω v := ⟨hv.finite,hv.continuous,hx,
    gradient_square_control (solution_profiles hv) hx⟩
  have hform := gm_form ho hf hgm hd hv
  have hlin := linear_equation ho hχ ha hb hl (background_heat hχ) hv
  have hctl := perturbation_flux_square hv ha hl
  have h4 (r : ℝ) (hr : 0 < r) : MemLp (v r) 4 (volume.restrict Ω) := by
    obtain ⟨_,_,h⟩ := hl
    exact (h _ (hform.1 r hr)).1
  have hfinite (r : ℝ) (hr : 0 < r) :
      MemLp (flux χ α v r) 2 (volume.restrict Ω) ∧ energySpace Ω (vortexForce χ α r) :=
    ⟨(flux_four α (h4 r hr) (ha.local_fourth _ hr.le).1).1, scalar_energy (hR r hr.le).1 α⟩
  have hweak : LocalControl Ω (flux χ α v) (vortexForce χ α)
      (fun φ => size Ω 4 φ + size Ω 2 φ) := by
    intro s hs t ht
    obtain ⟨M,hM,hm⟩ := form_slab hp hform hl hs ht
    refine ⟨M*M + |α| * (A*M + M*Real.sqrt A + B),by positivity,?_⟩
    intro r hr φ hφ
    have hr' := hs.trans_le hr.1
    have hxr := hform.1 _ hr'
    rw [force_identity ho hχ ha hb hbp hl hr' hxr hφ]
    exact first_force ha hr' (hR _ hr'.le) hB hM hxr (h4 _ hr')
      (hm _ hr).2.2 (hm _ hr).2.1 α hφ
  have hforce (r : ℝ) (hr : 0 < r) (hm : MemLp (v r) ⊤ (volume.restrict Ω))
      (φ : Field) (hφ : test Ω φ) :
      |forcePair Ω (flux χ α v) (vortexForce χ α) r φ| ≤
        transportCost Ω α A B v r * size Ω 2 φ := by
    rw [force_identity ho hχ ha hb hbp hl hr (hform.1 _ hr) hφ]
    exact strong_force_norm ha hr (hR _ hr.le) (hform.1 _ hr) hm α (test_formSpace ho hφ).1.1
  apply interior_positive_time hi hc hsup hA hB hp hform hctl hfinite hlin _ hforce
  intro s hs t ht
  obtain ⟨K,hK,htop⟩ := hi.smooth v _ _ hp hform hctl hfinite hlin hweak s hs t ht
  obtain ⟨M,hM,hm⟩ := form_slab hp hform hl hs ht
  refine ⟨K*M + |α| * (A*M + A*M + B),by positivity,?_⟩
  intro r hr φ hφ
  have hr' := hs.trans_le hr.1
  have he := cost_bound hA hB hr' α (hm r hr).1 (hm r hr).2.1 (htop r hr).2
  exact (hforce r hr' (htop r hr).1 φ hφ).trans
    (mul_le_mul_of_nonneg_right he (size_nonneg _ _ _))

end ExteriorFlow
