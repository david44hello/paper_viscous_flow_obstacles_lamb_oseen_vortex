-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.CompactJac
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.ProjectionPair

/-! # Subtract integrated Navier–Stokes equations to test a difference -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma flux_dotIntegral_sub {Ω : Region} {A B J : Plane → Matrix2}
    (hA : MemLp A 2 (volume.restrict Ω))
    (hB : MemLp B 2 (volume.restrict Ω))
    (hJ : MemLp J 2 (volume.restrict Ω)) :
    dotIntegral Ω (A - B) J = dotIntegral Ω A J - dotIntegral Ω B J := by
  rw [dotIntegral_eq_inner (hA.sub hB) hJ, dotIntegral_eq_inner hA hJ,
    dotIntegral_eq_inner hB hJ, MemLp.toLp_sub, inner_sub_left]

theorem driven_difference {Ω : Region} {u v : PathField} {F G : FluxPath}
    (hu : Driven Ω u F) (hv : Driven Ω v G)
    (hF : SquareControl Ω F) (hG : SquareControl Ω G)
    (hui : ∀ φ, test Ω φ → ∀ t ≥ 0, Integrable (fun x => inner ℝ (u t x) (φ x)) (volume.restrict Ω))
    (hvi : ∀ φ, test Ω φ → ∀ t ≥ 0, Integrable (fun x => inner ℝ (v t x) (φ x)) (volume.restrict Ω)) :
    Driven Ω (u-v) (F-G) := by
  intro φ hφ s hs t hst
  have ht : 0 ≤ t := hs.trans hst
  obtain ⟨huI, huE⟩ := hu φ hφ s hs t hst
  obtain ⟨hvI, hvE⟩ := hv φ hφ s hs t hst
  have hJ : MemLp (jac φ) 2 (volume.restrict Ω) :=
    (compact_weakJac (Ω := Ω) hφ.1 hφ.2.1).1
  have hT : 0 < t + 1 := by linarith
  obtain ⟨_, _, hFa⟩ := hF (t + 1) hT
  obtain ⟨_, _, hGa⟩ := hG (t + 1) hT
  have hinc : Ioc s t ⊆ Ioo (0 : ℝ) (t + 1) := by
    intro r hr
    exact ⟨lt_of_le_of_lt hs hr.1, lt_of_le_of_lt hr.2 (by linarith)⟩
  have hμ : volume.restrict (Ioc s t) ≤ volume.restrict (Ioo (0 : ℝ) (t + 1)) :=
    Measure.restrict_mono hinc le_rfl
  have hae :
      (fun r => dotIntegral Ω (F r) (jac φ) - dotIntegral Ω (G r) (jac φ))
        =ᵐ[volume.restrict (Ioc s t)]
      (fun r => dotIntegral Ω ((F - G) r) (jac φ)) := by
    filter_upwards [(ae_mono hμ) hFa, (ae_mono hμ) hGa] with r hrF hrG
    exact (flux_dotIntegral_sub hrF.1 hrG.1 hJ).symm
  have hpair (r : ℝ) (hr : 0 ≤ r) :
      dotIntegral Ω ((u - v) r) φ =
        dotIntegral Ω (u r) φ - dotIntegral Ω (v r) φ := by
    unfold dotIntegral
    simp only [Pi.sub_apply, inner_sub_left]
    exact integral_sub (hui φ hφ r hr) (hvi φ hφ r hr)
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp (huI.sub hvI)
    exact Integrable.congr hi hae
  · rw [hpair t ht, hpair s hs, sub_sub_sub_comm, huE, hvE,
      ← intervalIntegral.integral_sub huI hvI,
      intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst]
    exact integral_congr_ae hae

end ExteriorFlow
