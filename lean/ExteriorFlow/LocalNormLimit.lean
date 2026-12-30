-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # A local L² limit from bounded pointwise convergence -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

private lemma local_lpNorm_two (μ : Measure Plane) [IsFiniteMeasure μ]
    (f : Field) (hf : Continuous f) :
    lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have ht : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  have hpow (r : ℝ) : r ^ (2 : ℝ) = r ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast r 2
  rw [lpNorm_eq_integral_norm_rpow_toReal]
  · simp only [ht, hpow, Real.sqrt_eq_rpow, one_div]
  all_goals first | exact hf.aestronglyMeasurable | norm_num

theorem dominated_local {u : ℕ → Field} {w : Field} {B : ℝ}
    (hu : ∀ k, Continuous (u k)) (hw : Continuous w)
    (hb : ∀ k x, ‖u k x‖ ≤ B)
    (hp : ∀ x, Tendsto (fun k => u k x) atTop (𝓝 (w x))) {R : ℝ} :
    Tendsto (fun k => size (Metric.ball 0 R) 2 (u k - w)) atTop (𝓝 0) := by
  let μ : Measure Plane := volume.restrict (Metric.ball (0 : Plane) R)
  have : IsFiniteMeasure μ := by
    constructor
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : Plane) R).measure_lt_top
  have hwb (x : Plane) : ‖w x‖ ≤ B :=
    le_of_tendsto (hp x).norm (Eventually.of_forall fun k => hb k x)
  let v : ℕ → Field := fun k => u k - w
  have hv (k : ℕ) : Continuous (v k) := (hu k).sub hw
  have hvb (k : ℕ) (x : Plane) : ‖v k x‖ ≤ B + B :=
    (norm_sub_le (u k x) (w x)).trans (add_le_add (hb k x) (hwb x))
  have hs : Tendsto (fun k => ∫ x, ‖v k x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (B + B) ^ 2)
      (fun k => ((hv k).norm.pow 2).aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro k
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hvb k x) 2
    · refine ae_of_all _ fun x => ?_
      simpa [v] using
        ((hp x).sub (tendsto_const_nhds (x := w x))).norm.pow 2
  rw [integral_zero] at hs
  have htwo : ENNReal.ofReal 2 = 2 := by norm_num
  simp only [size, htwo]
  change Tendsto (fun k => lpNorm (v k) 2 μ) atTop (𝓝 0)
  have heq (k : ℕ) :
      lpNorm (v k) 2 μ = Real.sqrt (∫ x, ‖v k x‖ ^ 2 ∂μ) :=
    local_lpNorm_two μ (v k) (hv k)
  simp_rw [heq]
  simpa only [Function.comp_def, Real.sqrt_zero] using
    (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hs

end ExteriorFlow
