-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.OrbitNorm
public import ExteriorFlow.Perturbation
public import ExteriorFlow.StressContinuity
public import ExteriorFlow.SqrtConvolution
public import ExteriorFlow.Majorants
public import ExteriorFlow.Stationary

/-! # The nonlinear estimates from the linear Stokes formula -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v a : PathField}
    {S : ℝ → Field → Field}

theorem source_integrable (ho : IsOpen Ω) (ha : VortexEstimates Ω χ A)
    (hl : Ladyzhenskaya Ω) (hs : Solution Ω χ α v₀ v)
    (hr : StrongRegularity Ω v a) {s t : ℝ} (hs₀ : 0 ≤ s) (hst : s < t) :
    IntervalIntegrable (fun r => forcingSize Ω χ α v A r / Real.sqrt (t-r)) volume s t := by
  have hc := continuous_forcing ho ha hl hs hr
  obtain ⟨K,hK,_,hmajor⟩ := stress_majorant ha hr.1 hl α v₀
  have ht := hs₀.trans hst.le
  have hi := (envelope_integral (K := K) ht (stress_integrable (solution_profiles hs) t ht)).1
  have hsub : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst.le,uIcc_of_le ht]
    exact Icc_subset_Icc hs₀ le_rfl
  apply integrable_abel hs₀ hst _ hc
  refine (hi.mono_set hsub).mono_fun' ?_ ?_
  · rw [uIoc_of_le hst.le]
    exact (hc.mono (show Ioc s t ⊆ Ioi 0 from fun _ h => hs₀.trans_lt h.1)).aestronglyMeasurable
      measurableSet_Ioc
  · rw [uIoc_of_le hst.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r h
    have hr' := hs₀.trans_lt h.1
    rw [Real.norm_eq_abs,abs_of_nonneg (forcing_nonneg ha.positive hr'.le)]
    exact hmajor _ hr'

theorem source_from_linear (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hl : Ladyzhenskaya Ω) (hs : Solution Ω χ α v₀ v)
    (hr : StrongRegularity Ω v a) (hS : StokesEvolution Ω S)
    (hb : StationaryBackground Ω χ) (hh : BackgroundHeat Ω χ)
    (ht : HeatTesting Ω S) (hR : RemainderData Ω χ) :
    SourceEstimates Ω χ α v₀ v S A := by
  have hlin := linear_equation ho hχ ha hb hl hh hs
  have hpair := orbit_identity ht hR ha hs hl hlin
  exact source_estimates ho ht hS ha hr.1 hl hs hpair
    (fun _ h _ h' => source_integrable ho ha hl hs hr h h')

end ExteriorFlow
