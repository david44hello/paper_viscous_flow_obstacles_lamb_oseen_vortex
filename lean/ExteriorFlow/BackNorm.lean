-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing

/-! # A norm estimate from pairing a difference with itself -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem norm_from_pair {Ω : Region} {u v : Field} {s t : ℝ} {g f : ℝ → ℝ}
    (hst : s ≤ t) (hu : energySpace Ω u) (hv : energySpace Ω v)
    (hg : IntervalIntegrable g volume s t) (hf : IntervalIntegrable f volume s t)
    (hp : ∀ᵐ r ∂volume.restrict (Ioo s t), |g r| ≤ f r * size Ω 2 (u-v))
    (he : dotIntegral Ω u (u-v) = dotIntegral Ω v (u-v) + ∫ r in s..t, g r)
    (hn : 0 ≤ ∫ r in s..t, f r) :
    size Ω 2 (u-v) ≤ ∫ r in s..t, f r := by
  have huv : MemLp (u-v) 2 (volume.restrict Ω) := hu.1.sub hv.1
  have hsq : (∫ r in s..t, g r) = size Ω 2 (u-v) ^ 2 := by
    calc
      _ = dotIntegral Ω u (u-v) - dotIntegral Ω v (u-v) := by
        rw [he, add_sub_cancel_left]
      _ = inner ℝ (huv.toLp (u-v)) (huv.toLp (u-v)) := by
        rw [dotIntegral_eq_inner hu.1 huv, dotIntegral_eq_inner hv.1 huv,
          ← inner_sub_left, ← MemLp.toLp_sub]
      _ = _ := by
        rw [real_inner_self_eq_norm_sq, norm_toLp_eq_size huv]
  have hμ : volume.restrict (Ioo s t) = volume.restrict (Ioc s t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  rw [hμ] at hp
  have hg' : Integrable g (volume.restrict (Ioc s t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hg
  have hf' : Integrable f (volume.restrict (Ioc s t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hf
  have hle : (∫ r in s..t, g r) ≤
      (∫ r in s..t, f r) * size Ω 2 (u-v) := by
    rw [intervalIntegral.integral_of_le hst, intervalIntegral.integral_of_le hst,
      ← integral_mul_const]
    apply integral_mono_ae hg' (hf'.mul_const _)
    exact hp.mono fun r hr => (le_abs_self (g r)).trans hr
  rw [hsq, pow_two] at hle
  by_cases hpos : 0 < size Ω 2 (u-v)
  · exact le_of_mul_le_mul_right hle hpos
  · exact (le_of_not_gt hpos).trans hn

end ExteriorFlow
