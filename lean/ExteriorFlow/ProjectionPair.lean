-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing

/-! # Density estimate for the weak trace -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem integrable_field_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Region} {v w : Plane → E}
    (hv : MemLp v 2 (volume.restrict Ω))
    (hw : MemLp w 2 (volume.restrict Ω)) :
    Integrable (fun x => inner ℝ (v x) (w x)) (volume.restrict Ω) := by
  have hmul : Integrable (fun x => ‖v x‖ * ‖w x‖) (volume.restrict Ω) :=
    hv.norm.integrable_mul hw.norm
  refine hmul.mono' ?_ ?_
  · exact hv.aestronglyMeasurable.inner hw.aestronglyMeasurable
  · filter_upwards with x
    exact norm_inner_le_norm (v x) (w x)

theorem pairing_difference {Ω : Region} {v φ ψ : Field}
    (hv : energySpace Ω v) (hφ : energySpace Ω φ) (hψ : energySpace Ω ψ) :
    |dotIntegral Ω v φ - dotIntegral Ω v ψ| ≤ size Ω 2 v * size Ω 2 (φ-ψ) := by
  have heq : dotIntegral Ω v (φ - ψ) = dotIntegral Ω v φ - dotIntegral Ω v ψ := by
    unfold dotIntegral
    simp only [Pi.sub_apply, inner_sub_right]
    exact integral_sub (integrable_field_inner hv.1 hφ.1)
      (integrable_field_inner hv.1 hψ.1)
  rw [← heq]
  exact pairing_bound hv.1 (hφ.1.sub hψ.1)

theorem pairing_zero {Ω : Region} {u v : Field} (hu : energySpace Ω u)
    (hv : energySpace Ω v) (hz : size Ω 2 (u-v) ^ 2 = 0) : u =ᵐ[volume.restrict Ω] v := by
  have hm : MemLp (u - v) 2 (volume.restrict Ω) := hu.1.sub hv.1
  have h0 : size Ω 2 (u - v) = 0 := sq_eq_zero_iff.mp hz
  unfold size at h0
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at h0
  have hreal : (eLpNorm (u - v) 2 (volume.restrict Ω)).toReal = 0 := by
    simpa [lpNorm, hm.aestronglyMeasurable, hm] using h0
  have he : eLpNorm (u - v) 2 (volume.restrict Ω) = 0 := by
    rw [← ENNReal.ofReal_toReal hm.eLpNorm_lt_top.ne, hreal, ENNReal.ofReal_zero]
  have hae : (u - v) =ᵐ[volume.restrict Ω] 0 := by
    rw [eLpNorm_eq_zero_iff] at he
    · exact he
    norm_num
  filter_upwards [hae] with x hx
  exact sub_eq_zero.mp hx

end ExteriorFlow
