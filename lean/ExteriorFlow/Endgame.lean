-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Variation
public import ExteriorFlow.GradientDecay
public import ExteriorFlow.Convolution
public import ExteriorFlow.CutoffLimit
public import ExteriorFlow.Statements

/-! # From scaled fourth-norm decay to energy and gradient decay -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

/-- A scalar majorant for the divergence forcing including a remainder term. -/
def load (C : ℝ) (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  w t ^ 2 + C * w t / t ^ ((1:ℝ)/4) + C / (1+t)

theorem load_decay {w : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hw : Tendsto (fun t => t ^ ((1:ℝ)/4) * w t) atTop (𝓝 0)) :
    Tendsto (fun t => Real.sqrt t * load C w t) atTop (𝓝 0) := by
  have tail : Tendsto (fun t : ℝ => Real.sqrt t * (C / (1+t))) atTop (𝓝 0) := by
    have hC : Tendsto (fun _ : ℝ => C) atTop (𝓝 C) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hC.div_atTop Real.tendsto_sqrt_atTop) ?_ ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      change Real.sqrt t * (C/(1+t)) ≤ C / Real.sqrt t
      rw [le_div_iff₀ (by positivity : 0 < Real.sqrt t)]
      calc
        _ = t * (C / (1+t)) := by
          rw [mul_right_comm, ← sq, Real.sq_sqrt ht.le]
        _ ≤ C := by field_simp; linarith
  have hlim := ((hw.pow 2).add (hw.const_mul C)).add tail
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have ht4 : 0 < t ^ ((1:ℝ)/4) := by positivity
  have hs : Real.sqrt t = (t ^ ((1:ℝ)/4)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast ht.le]
    norm_num
  dsimp only [load]
  rw [hs]
  field_simp

theorem velocity_decay {w v h : ℝ → ℝ} {C : ℝ} (hc : 0 < C)
    (hw : Tendsto (fun t => t ^ ((1:ℝ)/4) * w t) atTop (𝓝 0))
    (hp : ∀ t ≥ 0, 0 ≤ w t) (hv : ∀ t ≥ 1, 0 ≤ v t)
    (hi : ∀ t ≥ 0, IntervalIntegrable (load C w) volume 0 t)
    (hh : Tendsto h atTop (𝓝 0))
    (hd : ∀ t ≥ 1, v t ≤ h t +
      ∫ r in (0:ℝ)..t, load C w r / Real.sqrt (t-r)) :
    Tendsto v atTop (𝓝 0) := by
  have hp' : ∀ t ≥ 0, 0 ≤ load C w t := by
    intro t ht
    have := hp t ht
    unfold load
    positivity
  have hlim := hh.add (convolution_tendsto hp' hi (load_decay hc hw))
  rw [add_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_atTop.2 ⟨1,hv⟩) (eventually_atTop.2 ⟨1,hd⟩)

theorem gradient_decay_of_smoothing {v y z : ℝ → ℝ} {C N : ℝ}
    (hp : RegularProfiles (fun t => v t ^ 2) y z)
    (hc : 0 < C) (hi : GradientInequality (fun t => v t ^ 2) y z C)
    (hs : Smoothing (fun t => v t ^ 2) y z)
    (hN : 0 < N) (hn : ∀ t ≥ 0, v t ^ 2 ≤ N)
    (hv : Tendsto v atTop (𝓝 0)) :
    Tendsto (fun t => t * y t) atTop (𝓝 0) := by
  obtain ⟨K,hK,hsm⟩ := hs N hN
  have hboth (t : ℝ) (ht : 1 ≤ t) : SmoothBound y z t K :=
    hsm t ht (fun s h => hn s (by linarith [h.1]))
  have hy : ∀ t ≥ 1, t * y t ≤ K := by
    intro t ht
    have ht0 : 0 ≤ t := by linarith
    have hz : 0 ≤ ∫ r in 3*t/4..t, z r :=
      intervalIntegral.integral_nonneg (by linarith)
        (fun r hr => hp.stokes_nonneg r (by linarith [hr.1]))
    exact (le_add_of_nonneg_right (mul_nonneg ht0 hz)).trans (hboth t ht)
  obtain ⟨B, hB, hinc⟩ := short_interval_estimate hp hc hN hK hi hn hy
  refine gradient_tendsto (C := max K B) (lt_max_of_lt_left hK) hv
    (fun t ht => hp.grad_nonneg t (by linarith)) hp.stokes_nonneg
    (fun t ht => hp.stokes_int _ (by linarith) t (by linarith)) ?_ hp.pairing ?_
  · intro t ht
    have h0 : 0 ≤ t := by linarith
    exact (le_add_of_nonneg_left (mul_nonneg h0 (hp.grad_nonneg t h0))).trans
      ((hboth t (by linarith)).trans (le_max_left _ _))
  · intro t ht s hs
    apply (hinc t ht s hs).trans
    have hts := sub_nonneg.mpr hs.2
    gcongr
    exact le_max_right _ _

theorem scaled_gradient_of_square {g : ℝ → ℝ} (hg : ∀ t ≥ 0, 0 ≤ g t)
    (h : Tendsto (fun t => t * (g t)^2) atTop (𝓝 0)) :
    Tendsto (fun t => Real.sqrt t * g t) atTop (𝓝 0) := by
  have hs := h.sqrt
  rw [Real.sqrt_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (Real.sqrt_mul ht _).trans (by rw [Real.sqrt_sq (hg t ht)])

end ExteriorFlow
