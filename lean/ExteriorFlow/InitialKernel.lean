-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.LinearKernels
public import ExteriorFlow.TestContinuity

/-! # The heat evolution of the initial vorticity in distributions -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem initial_convolution (hh : GaussianOperators) {β : ℝ} {V : PathField}
    (hv : PlaneSolution β V) (hw : WeakTrace V) : InitialConvolution β (totalCurl β V) := by
  intro t ht x
  obtain ⟨p,hp,hc,hr⟩ := hh.rotated x
  obtain ⟨K,hK,hv'⟩ := hv.bounded
  have hb (s : ℝ) (hs : 0 < s) : size univ 2 (V s) ≤ K :=
    (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _ _ _))).trans
      (hv' s hs)
  have hlim : Tendsto (fun s => t-s) (𝓝[>] (0:ℝ)) (𝓝 t) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [sub_zero] using (tendsto_const_nhds (x := t)).sub hi
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < t-s := hlim.eventually (lt_mem_nhds ht)
  have htest := weak_moving_test (p := fun s => p (t-s)) hw hv.finite hK hb (hp _ ht)
    (hpos.mono fun _ h => hp _ h) ((hc t ht).comp hlim)
  have hadd := (tendsto_const_nhds (x := β * gaussian t x)).add htest
  rw [add_zero] at hadd
  apply hadd.congr'
  filter_upwards [self_mem_nhdsWithin,hpos] with s hs hts
  have hs' : 0 < s := hs
  obtain ⟨hi,hG⟩ := hh.semigroup (t-s) hts s hs' x
  obtain ⟨hj,hC⟩ := hr _ hts _ (hv.finite _ hs') (hv.gradient _ hs')
  have he : (fun y => gaussian (t-s) (x-y) * totalCurl β V s y) =
      (fun y => β * (gaussian (t-s) (x-y) * gaussian s y) +
        gaussian (t-s) (x-y) * curl (V s) y) := by
    funext y
    unfold totalCurl
    ring
  rw [show s + (t-s) = t by ring] at hG
  unfold heatAction at hG hC ⊢
  rw [he, integral_add (hi.const_mul β) hj,integral_const_mul,hG,hC]

end ExteriorFlow
