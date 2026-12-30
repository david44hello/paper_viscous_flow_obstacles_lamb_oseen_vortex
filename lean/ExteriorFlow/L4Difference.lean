-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.FormSub
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.Forcing

/-! # Fourth norm convergence from L2 and bounded gradients -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem dist_inL2_eq_size_sub {E : Type} [NormedAddCommGroup E]
    {Ω : Region} {f g w : Plane → E}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (hw : MemLp w 2 (volume.restrict Ω))
    (he : w =ᵐ[volume.restrict Ω] f - g) :
    dist (inL2 Ω f) (inL2 Ω g) = size Ω 2 w := by
  have heq : (hf.sub hg).toLp (f - g) = hw.toLp w := by
    apply Lp.ext
    exact (hf.sub hg).coeFn_toLp.trans (he.symm.trans hw.coeFn_toLp.symm)
  rw [dist_eq_norm, ← norm_toLp_eq_size hw, ← heq, MemLp.toLp_sub]
  · simp only [inL2, dite_eq_left hf, dite_eq_left hg]
  · exact hf
  · exact hg

theorem fourth_small {Ω : Region} (ho : IsOpen Ω) (hL : Ladyzhenskaya Ω)
    {v : PathField} {t : ℝ} (ht : 0 < t)
    (hx : ∀ r > 0, formSpace Ω (v r))
    (hc : ContinuousAt (fun r => inL2 Ω (v r)) t)
    (hg : ContinuousAt (fun r => inL2 Ω (grad Ω (v r))) t) :
    Tendsto (fun r => size Ω 4 (v r - v t)) (𝓝 t) (𝓝 0) := by
  obtain ⟨B, _, hB⟩ := hL
  have hv : Tendsto (fun r => dist (inL2 Ω (v r)) (inL2 Ω (v t)))
      (𝓝 t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hc.tendsto
  have hgrad : Tendsto (fun r =>
      dist (inL2 Ω (grad Ω (v r))) (inL2 Ω (grad Ω (v t))))
      (𝓝 t) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp hg.tendsto
  have hconst : Tendsto (fun _ : ℝ => B) (𝓝 t) (𝓝 B) :=
    tendsto_const_nhds
  have hupper : Tendsto (fun r =>
      B * dist (inL2 Ω (v r)) (inL2 Ω (v t)) *
        dist (inL2 Ω (grad Ω (v r))) (inL2 Ω (grad Ω (v t))))
      (𝓝 t) (𝓝 0) := by
    simpa only [mul_zero] using (hconst.mul hv).mul hgrad
  have hsq : Tendsto (fun r => size Ω 4 (v r - v t) ^ 2)
      (𝓝 t) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun r => sq_nonneg _
    · filter_upwards [Ioi_mem_nhds ht] with r hr
      have hxr := hx r hr
      have hxt := hx t ht
      obtain ⟨hsub, heq⟩ := form_space_sub ho hxr hxt
      rw [dist_inL2_eq_size_sub hxr.1.1 hxt.1.1 hsub.1.1
            Filter.EventuallyEq.rfl,
          dist_inL2_eq_size_sub (grad_of_exists hxr.2.1).1
            (grad_of_exists hxt.2.1).1 (grad_of_exists hsub.2.1).1 heq]
      exact (hB _ hsub).2
  have hsqrt (r : ℝ) :
      Real.sqrt (size Ω 4 (v r - v t) ^ 2) = size Ω 4 (v r - v t) :=
    Real.sqrt_sq (size_nonneg _ _ _)
  simpa only [hsqrt, Real.sqrt_zero] using hsq.sqrt

end ExteriorFlow
