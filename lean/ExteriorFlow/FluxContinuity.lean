-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing

/-! # L2 continuity of the stress from continuity of both quadratic fields -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem dist_inL2_eq_size_sub {Ω : Region} {f g : Plane → Matrix2}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    dist (inL2 Ω f) (inL2 Ω g) = size Ω 2 (f - g) := by
  simp only [dist_eq_norm, inL2, dite_eq_left hf, dite_eq_left hg]
  rw [← norm_toLp_eq_size (hf.sub hg), MemLp.toLp_sub]

private theorem continuousAt_inL2_of_size_sub {Ω : Region}
    {F : ℝ → Plane → Matrix2} {t : ℝ}
    (ht : 0 < t)
    (hf : ∀ s > 0, MemLp (F s) 2 (volume.restrict Ω))
    (hc : Tendsto (fun s => size Ω 2 (F s - F t)) (𝓝 t) (𝓝 0)) :
    ContinuousAt (fun s => inL2 Ω (F s)) t := by
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine hc.congr' ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (dist_inL2_eq_size_sub (hf s hs) (hf t ht)).symm

theorem size_difference_continuous {Ω : Region} {F G : ℝ → Plane → Matrix2} {t : ℝ}
    (ht : 0 < t)
    (hf : ∀ s > 0, MemLp (F s) 2 (volume.restrict Ω))
    (hg : ∀ s > 0, MemLp (G s) 2 (volume.restrict Ω))
    (hc : Tendsto (fun s => size Ω 2 (F s - F t)) (𝓝 t) (𝓝 0))
    (hc' : Tendsto (fun s => size Ω 2 (G s - G t)) (𝓝 t) (𝓝 0)) :
    ContinuousAt (fun s => size Ω 2 (F s-G s)) t := by
  have hF := continuousAt_inL2_of_size_sub ht hf hc
  have hG := continuousAt_inL2_of_size_sub ht hg hc'
  have hd : Tendsto (fun s => dist (inL2 Ω (F s)) (inL2 Ω (G s)))
      (𝓝 t) (𝓝 (dist (inL2 Ω (F t)) (inL2 Ω (G t)))) :=
    hF.dist hG
  change Tendsto (fun s => size Ω 2 (F s - G s)) (𝓝 t)
    (𝓝 (size Ω 2 (F t - G t)))
  rw [← dist_inL2_eq_size_sub (hf t ht) (hg t ht)]
  refine hd.congr' ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact dist_inL2_eq_size_sub (hf s hs) (hg s hs)

end ExteriorFlow
