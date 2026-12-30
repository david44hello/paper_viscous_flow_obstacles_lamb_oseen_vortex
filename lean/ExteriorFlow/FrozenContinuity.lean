-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.Forcing

/-! # Continuous energy orbit after freezing -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem frozen_memLp_difference {Ω : Region} {χ : Plane → ℝ}
    {A r s : ℝ} (ha : VortexEstimates Ω χ A) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    MemLp (truncated χ r - truncated χ s) 2 (volume.restrict Ω) := by
  rcases le_total r s with hrs | hsr
  · exact (ha.difference s hs r ⟨hr, hrs⟩).1
  · simpa only [neg_sub] using (ha.difference r hr s ⟨hs, hsr⟩).1.neg

private theorem frozen_inL2_eq {Ω : Region} {f : Field}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    inL2 Ω f = hf.toLp f := by
  rw [inL2, dite_eq_left hf]

private theorem frozen_dist_eq_size {Ω : Region} {f g : Field}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    dist (inL2 Ω f) (inL2 Ω g) = size Ω 2 (f - g) := by
  rw [dist_eq_norm, frozen_inL2_eq hf, frozen_inL2_eq hg,
    ← MemLp.toLp_sub hf hg, norm_toLp_eq_size]

private theorem frozen_difference_continuous {Ω : Region} {χ : Plane → ℝ}
    {A T : ℝ} (hT : 0 ≤ T) (ha : VortexEstimates Ω χ A) :
    ContinuousOn
      (fun r => inL2 Ω (truncated χ r - truncated χ T)) (Ici 0) := by
  let b : PathField := fun r => truncated χ r - truncated χ T
  have hb : ∀ r ≥ 0, MemLp (b r) 2 (volume.restrict Ω) := by
    intro r hr
    exact frozen_memLp_difference ha hr hT
  have hdist : ∀ r ≥ 0, ∀ s ≥ 0, r ≤ s →
      dist (inL2 Ω (b r)) (inL2 Ω (b s)) ^ 2 ≤
        A * (Real.log (1 + s) - Real.log (1 + r)) := by
    intro r hr s hs hrs
    have he : b r - b s = truncated χ r - truncated χ s := by
      dsimp only [b]
      abel
    rw [frozen_dist_eq_size (hb r hr) (hb s hs), he]
    exact (ha.difference s hs r ⟨hr, hrs⟩).2
  change ContinuousOn (fun r => inL2 Ω (b r)) (Ici 0)
  intro s hs
  have hs0 : 0 ≤ s := hs
  have hlog : ContinuousAt (fun r : ℝ => Real.log (1 + r)) s := by
    have hadd : ContinuousAt (fun r : ℝ => 1 + r) s := by
      fun_prop
    exact hadd.log (by linarith)
  have hmajor : ContinuousAt
      (fun r : ℝ => Real.sqrt (A * |Real.log (1 + r) - Real.log (1 + s)|)) s :=
    (continuousAt_const.mul (hlog.sub continuousAt_const).abs).sqrt
  have hlim : Tendsto
      (fun r : ℝ => Real.sqrt (A * |Real.log (1 + r) - Real.log (1 + s)|))
      (𝓝 s) (𝓝 0) := by
    simpa only [sub_self, abs_zero, mul_zero, Real.sqrt_zero] using hmajor.tendsto
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (hlim.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : 0 ≤ r := hr
  have hsq : dist (inL2 Ω (b r)) (inL2 Ω (b s)) ^ 2 ≤
      A * |Real.log (1 + r) - Real.log (1 + s)| := by
    rcases le_total r s with hrs | hsr
    · rw [abs_sub_comm]
      exact (hdist r hr0 s hs0 hrs).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) ha.positive.le)
    · rw [dist_comm]
      exact (hdist s hs0 r hr0 hsr).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) ha.positive.le)
  calc
    dist (inL2 Ω (b r)) (inL2 Ω (b s)) =
        Real.sqrt (dist (inL2 Ω (b r)) (inL2 Ω (b s)) ^ 2) :=
      (Real.sqrt_sq dist_nonneg).symm
    _ ≤ Real.sqrt (A * |Real.log (1 + r) - Real.log (1 + s)|) :=
      Real.sqrt_le_sqrt hsq

private theorem frozen_inL2_add_smul {Ω : Region} {f g : Field} (α : ℝ)
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    inL2 Ω (f + α • g) = inL2 Ω f + α • inL2 Ω g := by
  have hfg : MemLp (f + α • g) 2 (volume.restrict Ω) :=
    hf.add (hg.const_smul α)
  rw [frozen_inL2_eq hfg, frozen_inL2_eq hf, frozen_inL2_eq hg]; rfl

theorem continuous_frozen {Ω : Region} {χ : Plane → ℝ} {α A T : ℝ}
    {v₀ : Field} {v : PathField} (hT : 0 ≤ T)
    (hv : Solution Ω χ α v₀ v) (ha : VortexEstimates Ω χ A) :
    ContinuousOn (fun r => inL2 Ω (velocity χ α v r - α • truncated χ T)) (Ici 0) := by
  have hb := frozen_difference_continuous hT ha
  have hα : ContinuousOn (fun _ : ℝ => α) (Ici 0) := continuousOn_const
  have hsm := hα.smul hb
  have hc := hv.continuous.add hsm
  refine hc.congr ?_
  intro r hr
  change inL2 Ω (velocity χ α v r - α • truncated χ T) =
    inL2 Ω (v r) + α • inL2 Ω (truncated χ r - truncated χ T)
  have he : velocity χ α v r - α • truncated χ T =
      v r + α • (truncated χ r - truncated χ T) := by
    unfold velocity
    rw [smul_sub]
    abel
  rw [he]
  exact frozen_inL2_add_smul α (hv.finite r hr).1
    (frozen_memLp_difference ha hr hT)

end ExteriorFlow
