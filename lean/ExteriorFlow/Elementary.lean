-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Forcing
public import ExteriorFlow.Existence

/-! # The integrable stress and the initial cost of freezing -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem stress_integrable {n y : ℝ → ℝ} (hp : Profiles n y) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (stress n y) volume 0 t := by
  have hi := hp.locally_integrable t ht
  have hroot : IntervalIntegrable (fun r => Real.sqrt (y r)) volume 0 t := by
    have hconst : IntervalIntegrable (fun _ => (1:ℝ)) volume 0 t := intervalIntegrable_const
    refine (hconst.add hi).mono_fun'
      (Real.continuous_sqrt.comp_aestronglyMeasurable (by rw [uIoc_of_le ht]; exact hi.aestronglyMeasurable)) ?_
    rw [uIoc_of_le ht]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hy := hp.grad_nonneg r hr.1.le
    simp only [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [Real.sq_sqrt hy, sq_nonneg (Real.sqrt (y r) - 1)]
  have hw : ContinuousOn (fun r => 1 / weight r) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    apply continuousOn_const.div
    · unfold weight
      fun_prop
    intro r hr
    have := hr.1
    unfold weight
    positivity
  apply (hroot.add hw.intervalIntegrable).continuousOn_mul
  rw [uIcc_of_le ht]
  exact Real.continuous_sqrt.comp_continuousOn (hp.continuous.mono Icc_subset_Ici_self)

theorem frozen_initial {Ω : Region} {χ : Plane → ℝ} {α A t s : ℝ} {v : PathField}
    (ha : VortexEstimates Ω χ A) (ht : 0 ≤ t) (hs : s ∈ Icc 0 t)
    (hv : energySpace Ω (v s)) :
    energy Ω (frozen χ α v t) s ≤ 2 * energy Ω v s +
      2 * α^2 * A * (Real.log (1+t) - Real.log (1+s)) := by
  have he : frozen χ α v t s = v s + α • (truncated χ s - truncated χ t) := by
    unfold frozen velocity
    rw [smul_sub,add_comm (α • truncated χ s) (v s),add_sub_assoc]
  obtain ⟨_,hd⟩ := ha.difference t ht s hs
  let d := truncated χ s - truncated χ t
  have ht' : size Ω 2 (v s + α • d) ≤ size Ω 2 (v s) + |α| * size Ω 2 d := by
    unfold size
    rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
    exact (lpNorm_add_le hv.1 (by norm_num)).trans_eq
      (by rw [lpNorm_const_smul]; simp [Real.norm_eq_abs])
  unfold energy
  rw [he]
  refine (pow_le_pow_left₀ (size_nonneg _ _ _) ht' 2).trans ?_
  have hid : (|α| * size Ω 2 d)^2 = α^2 * size Ω 2 d^2 := by rw [mul_pow,sq_abs]
  have hh : size Ω 2 d ^ 2 ≤ A * (Real.log (1+t) - Real.log (1+s)) := hd
  nlinarith only [hid, mul_le_mul_of_nonneg_left hh (sq_nonneg α),
    sq_nonneg (size Ω 2 (v s) - |α| * size Ω 2 d)]

end ExteriorFlow
