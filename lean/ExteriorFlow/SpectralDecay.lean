-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Decay of the heat multiplier of a strictly positive spectral measure -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem spectral_decay {μ : Measure ℝ} [IsFiniteMeasure μ] (hp : ∀ᵐ x ∂μ, 0 < x) :
    Tendsto (fun t : ℝ => ∫ x, Real.exp (-(2*t)*x) ∂μ) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => ∫ x, Real.exp (-(2*t)*x) ∂μ) atTop
      (𝓝 (∫ _x : ℝ, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ => (1 : ℝ)) ?_ ?_ (integrable_const _) ?_
    · filter_upwards with t
      exact (show Continuous (fun x : ℝ => Real.exp (-(2*t)*x)) by
        fun_prop).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      filter_upwards [hp] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity)) hx.le
    · filter_upwards [hp] with x hx
      refine Real.tendsto_exp_atBot.comp
        (show Tendsto (fun t : ℝ => -(2*t)*x) atTop atBot from ?_)
      refine tendsto_atBot.2 ?_
      intro b
      filter_upwards [eventually_ge_atTop (-b / (2*x))] with t ht
      have htx := (div_le_iff₀ (show 0 < 2*x by positivity)).mp ht
      linarith
  simpa only [integral_zero] using h

end ExteriorFlow
