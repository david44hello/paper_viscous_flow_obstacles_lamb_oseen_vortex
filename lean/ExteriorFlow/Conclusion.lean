-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Deductions
public import ExteriorFlow.Endgame
public import ExteriorFlow.LpCorrection
public import ExteriorFlow.GradientCorrection
public import ExteriorFlow.Transfer

/-! # Convergence to the untruncated vortex for every finite exponent -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v₀ : Field} {v a : PathField}
    {S : ℝ → Field → Field}

def CutoffGradient (Ω : Region) (χ : Plane → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 1, ∃ G, weakJac Ω (truncated χ t - theta t) G ∧ size Ω 2 G ≤ C/t

/-- Estimate before the time splitting of the Duhamel integral. -/
def EnergyDuhamel (Ω : Region) (v₀ : Field) (v : PathField) (S : ℝ → Field → Field) : Prop :=
  ∃ (f : ℝ → ℝ) (C : ℝ), 0 < C ∧ (∀ t ≥ 0, 0 ≤ f t) ∧
    (∀ t > 0, f t ≤ load C (fun s => size Ω 4 (v s)) t) ∧
    ∀ t ≥ 1, IntervalIntegrable (fun r => f r / Real.sqrt (t-r)) volume 0 t ∧
      size Ω 2 (v t) ≤ size Ω 2 (S t v₀) +
        ∫ r in (0:ℝ)..t, f r / Real.sqrt (t-r)

/-- A later convolution controls integrability on each earlier compact interval.
This avoids assuming separate measurability of the L⁴ majorant. -/
theorem local_integrability_of_convolution {f : ℝ → ℝ}
    (h : ∀ t ≥ 1, IntervalIntegrable (fun r => f r / Real.sqrt (t-r)) volume 0 t)
    (t : ℝ) (ht : 0 ≤ t) : IntervalIntegrable f volume 0 t := by
  have hi := h (t+1) (by linarith)
  have hsub : uIcc (0:ℝ) t ⊆ uIcc 0 (t+1) := by
    rw [uIcc_of_le ht,uIcc_of_le (by linarith : 0 ≤ t+1)]
    exact Icc_subset_Icc le_rfl (by linarith)
  have hc : ContinuousOn (fun r => Real.sqrt (t+1-r)) (uIcc 0 t) := by fun_prop
  apply ((hi.mono_set hsub).mul_continuousOn hc).congr
  rw [uIoc_of_le ht]
  intro r hr
  exact div_mul_cancel₀ _ (Real.sqrt_pos.2 (by linarith [hr.2] : 0 < t+1-r)).ne'

theorem perturbation_decay (he : EnergyConclusions Ω v₀ v a S)
    {C : ℝ} (hc : 0 < C)
    (hi : GradientInequality (energy Ω v) (enstrophy Ω v) (stokesSize Ω a) C)
    (h4 : FourthDecay Ω v) (hd : EnergyDuhamel Ω v₀ v S) :
    Tendsto (fun t => size Ω 2 (v t)) atTop (𝓝 0) ∧
    Tendsto (fun t => Real.sqrt t * size Ω 2 (grad Ω (v t))) atTop (𝓝 0) := by
  obtain ⟨f,K,hK,hf,hb,hduh⟩ := hd
  have hint := local_integrability_of_convolution (f := f) (fun t ht => (hduh t ht).1)
  have hforce : Tendsto (fun r => Real.sqrt r * f r) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (load_decay (w := fun t => size Ω 4 (v t)) hK h4.2) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with r hr
      exact mul_nonneg (Real.sqrt_nonneg _) (hf r hr)
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      exact mul_le_mul_of_nonneg_left (hb r hr) (Real.sqrt_nonneg _)
  have hlim := he.decay.add (convolution_tendsto hf hint hforce)
  rw [add_zero] at hlim
  have hv : Tendsto (fun t => size Ω 2 (v t)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => size_nonneg _ _ _)
      (eventually_atTop.2 ⟨1,fun t ht => (hduh t ht).2⟩)
  obtain ⟨N,hN,hb,_⟩ := he.bounded
  have hn : ∀ t ≥ 0, size Ω 2 (v t) ^ 2 ≤ N ^ 2 :=
    fun t ht => pow_le_pow_left₀ (size_nonneg _ _ _) (hb t ht) _
  have hy := gradient_decay_of_smoothing (v := fun t => size Ω 2 (v t))
    he.profiles hc hi he.smoothing (sq_pos_of_pos hN) hn hv
  exact ⟨hv, scaled_gradient_of_square (fun _ _ => size_nonneg _ _ _) hy⟩

private theorem lp_limit (hχ : Cutoff Ω χ) (hX : ∀ t > 0, formSpace Ω (v t))
    (hgn : Interpolation Ω)
    (hv : Tendsto (fun t => size Ω 2 (v t)) atTop (𝓝 0))
    (hg : Tendsto (fun t => Real.sqrt t * size Ω 2 (grad Ω (v t))) atTop (𝓝 0))
    {p : ℝ} (hp : 2 ≤ p) :
    (∀ t ≥ 1, MemLp (err α (velocity χ α v) t) (ENNReal.ofReal p) (volume.restrict Ω)) ∧
    Tendsto (fun t => t ^ ((1:ℝ)/2 - 1/p) * size Ω p (err α (velocity χ α v) t))
      atTop (𝓝 0) := by
  obtain ⟨C,hC,hp'⟩ := hgn p hp
  obtain ⟨hmem,K,hK,hbound⟩ := lp_correction (α := α) (v := v) hχ hp
    (fun t ht => (hp' _ (hX t (by linarith))).1)
  refine ⟨hmem, scaled_interpolation hp (K := max C K) (by positivity)
    (fun _ _ => size_nonneg _ _ _) (fun _ _ => size_nonneg _ _ _)
    (fun _ _ => size_nonneg _ _ _) ?_ hv hg⟩
  intro t ht
  have h := (hp' _ (hX t (by linarith))).2
  have h1 := size_nonneg Ω 2 (v t)
  have h2 := size_nonneg Ω 2 (grad Ω (v t))
  have ht0 : 0 < t := by linarith
  exact (hbound t ht).trans (add_le_add
    (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    (div_le_div_of_nonneg_right (le_max_right _ _) ht0.le))

/-- The last step of Theorem 1.1. The argument uses interpolation only for
the perturbation with zero trace. The cutoff is handled separately. -/
theorem full_vortex_limit (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (hX : ∀ t > 0, formSpace Ω (v t)) (hgn : Interpolation Ω) (hcut : CutoffGradient Ω χ)
    (hv : Tendsto (fun t => size Ω 2 (v t)) atTop (𝓝 0))
    (hg : Tendsto (fun t => Real.sqrt t * size Ω 2 (grad Ω (v t))) atTop (𝓝 0)) :
    Converges Ω α (velocity χ α v) := by
  have hlp := fun p hp => lp_limit (α := α) hχ hX hgn hv hg (p := p) hp
  obtain ⟨B,hB,hc⟩ := hcut
  obtain ⟨hw,K,hK,hb⟩ := gradient_correction (α := α) ho hχ hX hB hc
  refine ⟨fun t ht => ⟨hw t ht, fun p hp => (hlp p hp).1 t ht⟩, ?_, fun p hp => (hlp p hp).2⟩
  have hl2 : Tendsto (fun t => size Ω 2 (err α (velocity χ α v) t)) atTop (𝓝 0) := by
    simpa using (hlp 2 le_rfl).2
  have hdec : Tendsto (fun t : ℝ => K / Real.sqrt t) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := K)).div_atTop Real.tendsto_sqrt_atTop
  have hu := hl2.add (hg.add hdec)
  simp only [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact Eventually.of_forall fun t => add_nonneg (size_nonneg _ _ _)
      (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _ _ _))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have ht0 : 0 < t := by linarith
  have hid : Real.sqrt t * (K/t) = K / Real.sqrt t := by
    rw [eq_div_iff (by positivity : Real.sqrt t ≠ 0), mul_right_comm, ← sq,
      Real.sq_sqrt ht0.le, mul_div_cancel₀ _ ht0.ne']
  have h := mul_le_mul_of_nonneg_left (hb t ht) (Real.sqrt_nonneg t)
  rw [mul_add, hid] at h
  exact add_le_add le_rfl h

end ExteriorFlow
