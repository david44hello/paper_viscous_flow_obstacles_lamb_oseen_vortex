-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.L4Difference
public import ExteriorFlow.TimeStrong
public import ExteriorFlow.DiffTensor
public import ExteriorFlow.FluxDecomp
public import ExteriorFlow.VortexFourth
public import ExteriorFlow.FluxContinuity
public import ExteriorFlow.TensorPairing

/-! # Continuity of the nonlinear forcing at positive times -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v a : PathField}

private theorem scaled_background (ha : VortexEstimates Ω χ A) (α : ℝ)
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s => size Ω 4 (α • truncated χ s - α • truncated χ t)) (𝓝 t) (𝓝 0) := by
  have h := (background_fourth_small ht ha).const_mul |α|
  simpa only [← smul_sub,size,lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,mul_zero] using h

private theorem velocity_fourth (ho : IsOpen Ω) (ha : VortexEstimates Ω χ A)
    (hl : Ladyzhenskaya Ω) (hs : Solution Ω χ α v₀ v)
    (hr : StrongRegularity Ω v a) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun s => size Ω 4 (velocity χ α v s - velocity χ α v t)) (𝓝 t) (𝓝 0) := by
  have hc := hs.continuous.continuousAt (Ici_mem_nhds ht)
  have hg := (gradient_continuous hr).continuousAt (Ioi_mem_nhds ht)
  have hd := fourth_small ho hl ht hr.1 hc hg
  have hb := scaled_background ha α ht
  have hu := hb.add hd
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => size_nonneg _ _ _)) ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs'
  have h₁ := (ha.fourth s hs').1.const_smul α
  have h₂ := (ha.fourth t ht).1.const_smul α
  have he : velocity χ α v s - velocity χ α v t =
      (α • truncated χ s - α • truncated χ t) + (v s - v t) := by
    unfold velocity
    abel
  rw [he]
  unfold size
  rw [show ENNReal.ofReal (4:ℝ) = 4 by norm_num]
  exact lpNorm_add_le (h₁.sub h₂) (by norm_num)

theorem continuous_forcing (ho : IsOpen Ω) (ha : VortexEstimates Ω χ A)
    (hl : Ladyzhenskaya Ω) (hs : Solution Ω χ α v₀ v)
    (hr : StrongRegularity Ω v a) : ContinuousOn (forcingSize Ω χ α v A) (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have hvel := velocity_fourth ho ha hl hs hr ht
  obtain ⟨_,_,hL⟩ := hl
  have hb (s : ℝ) (hs : 0 < s) := (ha.fourth s hs).1.const_smul α
  have hu (s : ℝ) (hs : 0 < s) : MemLp (velocity χ α v s) 4 (volume.restrict Ω) :=
    (hb s hs).add (hL _ (hr.1 s hs)).1
  have hc := size_difference_continuous (Ω := Ω)
    (F := fun s => quadratic (velocity χ α v s)) (G := fun s => quadratic (α • truncated χ s))
    ht (fun s hs => mixed_mem (hu s hs) (hu s hs)) (fun s hs => mixed_mem (hb s hs) (hb s hs))
    (quadratic_continuous_at ht hu hvel)
    (quadratic_continuous_at (v := fun s => α • truncated χ s) ht hb (scaled_background ha α ht))
  have h₂ : ContinuousAt (fun r : ℝ => |α| * A / (1+r)) t := by fun_prop (disch := positivity)
  have he : forcingSize Ω χ α v A = (fun r => size Ω 2
      (quadratic (velocity χ α v r) - quadratic (α • truncated χ r)) + |α| * A / (1+r)) := by
    funext r
    rw [forcingSize, nonlinear_flux_identity]
  rw [he]
  exact (hc.add h₂).continuousWithinAt

end ExteriorFlow
