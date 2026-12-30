-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.Forcing
public import ExteriorFlow.Stress

/-! # Pairing two square integrable fields against a bounded matrix -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem size_norm_field {Ω : Region} {f : Field}
    (hf : MemLp f 2 (volume.restrict Ω)) :
    size Ω 2 (fun x => ‖f x‖) = size Ω 2 f := by
  rw [← norm_toLp_eq_size hf.norm, ← norm_toLp_eq_size hf,
    Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm]
  exact hf.aestronglyMeasurable

private theorem integral_norm_mul_norm_le {Ω : Region} {a v : Field}
    (ha : MemLp a 2 (volume.restrict Ω))
    (hv : MemLp v 2 (volume.restrict Ω)) :
    (∫ x in Ω, ‖a x‖ * ‖v x‖) ≤ size Ω 2 a * size Ω 2 v := by
  have h := pairing_bound ha.norm hv.norm
  rw [size_norm_field ha, size_norm_field hv] at h
  simpa only [dotIntegral, Real.inner_apply, mul_comm] using
    (le_abs_self _).trans h

theorem bounded_matrix_test {Ω : Region} {a v : Field} {J : Plane → Matrix2}
    {M : ℝ} (hm : 0 ≤ M) (ha : MemLp a 2 (volume.restrict Ω))
    (hv : MemLp v 2 (volume.restrict Ω))
    (he : ∀ᵐ x ∂volume.restrict Ω, ‖J x‖ ≤ M) :
    |dotIntegral Ω (fun x => tensor (a x) (v x)) J| ≤ M * size Ω 2 a * size Ω 2 v := by
  have hprod : Integrable (fun x => ‖a x‖ * ‖v x‖) (volume.restrict Ω) :=
    ha.norm.integrable_mul hv.norm
  unfold dotIntegral
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ ∫ x in Ω, M * (‖a x‖ * ‖v x‖) := by
      refine norm_integral_le_of_norm_le (hprod.const_mul M) ?_
      filter_upwards [he] with x hx
      change ‖inner ℝ (tensor (a x) (v x)) (J x)‖ ≤ M * (‖a x‖ * ‖v x‖)
      rw [Real.norm_eq_abs]
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [tensor_norm_eq, mul_comm M]
      exact mul_le_mul_of_nonneg_left hx (by positivity)
    _ = M * (∫ x in Ω, ‖a x‖ * ‖v x‖) := by
      rw [integral_const_mul]
    _ ≤ M * size Ω 2 a * size Ω 2 v := by
      rw [mul_assoc M]
      exact mul_le_mul_of_nonneg_left (integral_norm_mul_norm_le ha hv) hm

end ExteriorFlow
