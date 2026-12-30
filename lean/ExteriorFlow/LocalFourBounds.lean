-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Forcing
public import ExteriorFlow.LinearStokes
public import ExteriorFlow.LocalStokes
public import ExteriorFlow.StrongLinear
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing

/-! # Bounds of strong energy paths on compact intervals -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem slab_norm_inL2 {E : Type} [NormedAddCommGroup E]
    {Ω : Region} {f : Plane → E} (hf : MemLp f 2 (volume.restrict Ω)) :
    ‖inL2 Ω f‖ = size Ω 2 f := by
  unfold inL2
  rw [dite_eq_left hf, norm_toLp_eq_size]

theorem form_slab {Ω : Region} {v : PathField} (hp : EnergyPath Ω v)
    (hf : FormContinuous Ω v) (hl : Ladyzhenskaya Ω)
    {s t : ℝ} (hs : 0 < s) (_ht : s < t) :
    ∃ M : ℝ, 0 < M ∧ ∀ r ∈ Icc s t, size Ω 2 (v r) ≤ M ∧
      size Ω 2 (grad Ω (v r)) ≤ M ∧ size Ω 4 (v r) ≤ M := by
  obtain ⟨B, hB, hL⟩ := hl
  have hv : ContinuousOn (fun r => inL2 Ω (v r)) (Icc s t) :=
    hp.continuous.mono (fun _ hr => hs.le.trans hr.1)
  have hg : ContinuousOn (fun r => inL2 Ω (grad Ω (v r))) (Icc s t) :=
    hf.2.mono (fun _ hr => hs.trans_le hr.1)
  have hc : ContinuousOn (fun _ : ℝ => B) (Icc s t) :=
    continuousOn_const
  have hcont := (hv.norm.add hg.norm).add ((hc.mul hv.norm).mul hg.norm)
  obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine ⟨max 1 (C + 1), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro r hr
  have hform := hf.1 r (hs.trans_le hr.1)
  have hsum : ‖inL2 Ω (v r)‖ + ‖inL2 Ω (grad Ω (v r))‖ +
      B * ‖inL2 Ω (v r)‖ * ‖inL2 Ω (grad Ω (v r))‖ ≤ C :=
    hC ⟨r, hr, rfl⟩
  rw [slab_norm_inL2 hform.1.1,
    slab_norm_inL2 (grad_of_exists hform.2.1).1] at hsum
  have hu := size_nonneg Ω 2 (v r)
  have hgrad := size_nonneg Ω 2 (grad Ω (v r))
  have hprod := mul_nonneg (mul_nonneg hB.le hu) hgrad
  have hfour := (hL (v r) hform).2
  have hmax : C + 1 ≤ max 1 (C + 1) := le_max_right _ _
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hsum, hgrad, hprod, hmax]
  · linarith only [hsum, hu, hprod, hmax]
  · nlinarith only [hsum, hu, hgrad, hfour, hmax,
      sq_nonneg (size Ω 4 (v r) - 1 / 2)]

end ExteriorFlow
