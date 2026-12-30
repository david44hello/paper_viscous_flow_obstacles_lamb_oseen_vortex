-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # A smooth exterior domain with nonempty obstacle -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace ExteriorFlow

private theorem disk_connected :
    IsConnected ((Metric.closedBall (0 : Plane) 1)ᶜ) := by
  let m : Plane × ℝ → Plane := fun p => p.2 • p.1
  have hm : Continuous m := continuous_snd.smul continuous_fst
  have hdim : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast (show 1 < Module.finrank ℝ Plane by
      simp [Plane, finrank_euclideanSpace])
  have hs : IsConnected (Metric.sphere (0 : Plane) 1) :=
    isConnected_sphere hdim 0 zero_le_one
  have hi : IsConnected (Ioi (1 : ℝ)) :=
    ⟨⟨2, by norm_num⟩, isPreconnected_Ioi⟩
  have he :
      (Metric.closedBall (0 : Plane) 1)ᶜ =
        m '' (Metric.sphere (0 : Plane) 1 ×ˢ Ioi (1 : ℝ)) := by
    ext x
    rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
    constructor
    · intro hx
      have hx0 : 0 < ‖x‖ := lt_trans zero_lt_one hx
      refine ⟨(‖x‖⁻¹ • x, ‖x‖), ⟨?_, hx⟩, ?_⟩
      · change ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Plane) 1
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hx0), inv_mul_cancel₀ hx0.ne']
      · change ‖x‖ • (‖x‖⁻¹ • x) = x
        rw [smul_smul, mul_inv_cancel₀ hx0.ne', one_smul]
    · rintro ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩
      change y ∈ Metric.sphere (0 : Plane) 1 at hy
      change 1 < r at hr
      change 1 < ‖r • y‖
      rw [Metric.mem_sphere, dist_zero_right] at hy
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (lt_trans zero_lt_one hr),
        hy, mul_one]
      exact hr
  rw [he]
  exact (hs.prod hi).image m hm.continuousOn

private theorem disk_boundary_norm (x : Plane)
    (hx : x ∈ frontier ((Metric.closedBall (0 : Plane) 1)ᶜ)) :
    ‖x‖ = 1 := by
  rw [frontier_compl] at hx
  change x ∈ closure (Metric.closedBall (0 : Plane) 1) ∧
    x ∉ interior (Metric.closedBall (0 : Plane) 1) at hx
  rw [Metric.isClosed_closedBall.closure_eq, Metric.mem_closedBall,
    dist_zero_right] at hx
  refine le_antisymm hx.1 (le_of_not_gt ?_)
  intro h
  have hsub : Metric.ball (0 : Plane) 1 ⊆
      interior (Metric.closedBall (0 : Plane) 1) :=
    interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
  apply hx.2
  apply hsub
  rwa [Metric.mem_ball, dist_zero_right]

private theorem disk_norm_sq_smooth :
    ContDiff ℝ ∞ (fun x : Plane => ‖x‖ ^ 2) := by
  exact contDiff_norm_sq (𝕜 := ℝ)

private theorem disk_fderiv_ne_zero (x : Plane) (hx : ‖x‖ = 1) :
    fderiv ℝ (fun y : Plane => ‖y‖ ^ 2 - 1) x ≠ 0 := by
  have hd := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sub_const (1 : ℝ)
  rw [hd.fderiv]
  intro hz
  have h := congrArg (fun L : Plane →L[ℝ] ℝ => L x) hz
  norm_num [two_smul, real_inner_self_eq_norm_sq, hx] at h

private theorem disk_mem_iff (y : Plane) :
    y ∈ (Metric.closedBall (0 : Plane) 1)ᶜ ↔ 0 < ‖y‖ ^ 2 - 1 := by
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
  constructor
  · intro hy
    nlinarith [sq_nonneg (‖y‖ - 1)]
  · intro hy
    by_contra! h
    have hsq := pow_le_pow_left₀ (norm_nonneg y) h 2
    linarith

theorem exterior_disk : Exterior ((Metric.closedBall (0 : Plane) 1)ᶜ) := by
  refine ⟨disk_connected, Metric.isClosed_closedBall.isOpen_compl, ?_, ?_, ?_⟩
  · rw [compl_compl]
    exact isCompact_closedBall (0 : Plane) 1
  · rw [compl_compl]
    exact ⟨0, by simp [Metric.mem_closedBall]⟩
  · intro x hx
    have hn := disk_boundary_norm x hx
    refine ⟨univ, univ_mem, fun y : Plane => ‖y‖ ^ 2 - 1, ?_, ?_,
      disk_fderiv_ne_zero x hn, ?_⟩
    · exact (disk_norm_sq_smooth.sub contDiff_const).contDiffOn
    · simp [hn]
    · intro y _
      exact disk_mem_iff y

theorem cutoff_disk : Cutoff ((Metric.closedBall (0 : Plane) 1)ᶜ)
    (fun x => Real.smoothTransition ((‖x‖^2 - 4)/12)) := by
  refine ⟨?_, ?_, ?_, (2 : ℝ), by norm_num, ?_, ?_, ?_⟩
  · have hq : ContDiff ℝ ∞ (fun x : Plane => (‖x‖ ^ 2 - 4) / 12) := by
      simp only [div_eq_mul_inv]
      exact (disk_norm_sq_smooth.sub contDiff_const).mul contDiff_const
    exact Real.smoothTransition.contDiff.comp hq
  · intro x y h
    rw [h]
  · intro x
    constructor
    · apply Real.smoothTransition.nonneg
    · apply Real.smoothTransition.le_one
  · rw [compl_compl]
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  · intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    have hsq := pow_le_pow_left₀ (norm_nonneg x) hx 2
    linarith
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    have hsq := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2 * 2) hx 2
    linarith

end ExteriorFlow
