-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane

/-! # The endpoint singularities of the heat estimates are integrable -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem core_strictly_positive {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    0 < coreIntegral a b t := by
  unfold coreIntegral
  rw [scale_beta ht]
  refine mul_pos (Real.rpow_pos_of_pos ht _) ?_
  rw [intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num)]
  have hn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioc (0 : ℝ) 1)]
      (fun u : ℝ => (1-u)^a * u^b) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hu.2) _)
      (Real.rpow_nonneg hu.1.le _)
  refine (integral_pos_iff_support_of_nonneg_ae hn (beta_finite ha hb).1).2 ?_
  have hs : Ioo (0 : ℝ) 1 ⊆ Ioc 0 1 :=
    fun _ hx => ⟨hx.1, hx.2.le⟩
  have hm : 0 < volume.restrict (Ioc (0 : ℝ) 1) (Ioo 0 1) := by
    rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hs,
      Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)
  refine hm.trans_le (measure_mono ?_)
  intro u hu
  exact (mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) a)
    (Real.rpow_pos_of_pos hu.1 b)).ne'

theorem core_integrable {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    IntervalIntegrable (fun r => (t-r)^a * r^b) volume 0 t := by
  have hp := core_strictly_positive ha hb ht
  unfold coreIntegral at hp
  rw [intervalIntegral.integral_of_le ht.le] at hp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
  by_contra h
  exact hp.ne' (integral_undef h)

theorem core_positive {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    0 ≤ coreIntegral a b t := by
  exact (core_strictly_positive ha hb ht).le

end ExteriorFlow
