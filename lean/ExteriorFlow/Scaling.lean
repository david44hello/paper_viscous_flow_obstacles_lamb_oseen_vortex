-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Limits
public import ExteriorFlow.BallAveraging

/-! # Relating physical balls to unit balls of the rescaled velocity -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal Pointwise
noncomputable section
namespace ExteriorFlow

open Metric

theorem integral_extended_power {E : Type} [NormedAddCommGroup E] {Ω : Region}
    (ho : MeasurableSet Ω) {f : Plane → E} {p : ℕ} (hp : p ≠ 0)
    (hf : MemLp f (p : ℝ≥0∞) (volume.restrict Ω)) :
    Integrable (fun x => ‖Ω.indicator f x‖^p) volume ∧
    (∫ x, ‖Ω.indicator f x‖^p) = size Ω p f ^ p := by
  have hext := (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hf
  refine ⟨hext.integrable_norm_pow hp,?_⟩
  have hind : (fun x => ‖Ω.indicator f x‖^p) = Ω.indicator (fun x => ‖f x‖^p) := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx,hp]
  rw [hind,integral_indicator ho,size,ENNReal.ofReal_natCast]
  rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hf.aestronglyMeasurable,
    ENNReal.toReal_natCast]
  simp only [Real.rpow_natCast]
  have hnn : 0 ≤ ∫ x in Ω, ‖f x‖^p := integral_nonneg (fun _ => by positivity)
  rw [← Real.rpow_mul_natCast hnn,inv_mul_cancel₀ (by exact_mod_cast hp : (p : ℝ) ≠ 0),
    Real.rpow_one]

private lemma mass_integral {f : Field} {x : Plane} {R : ℝ}
    (hf : AEStronglyMeasurable f volume) :
    mass f x R = ∫ y in ball x R, ‖f y‖^2 := by
  rw [mass,size,lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hf.restrict]
  have htwo : (ENNReal.ofReal (2:ℝ)).toReal = 2 := by norm_num
  rw [htwo, show (2:ℝ)⁻¹ = 1/2 by norm_num,← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg (fun y => Real.rpow_nonneg (norm_nonneg _) _))]
  simp

theorem scaled_mass {Ω : Region} (ho : MeasurableSet Ω) {v : PathField} {T : ℝ}
    (ht : 0 < T) (hv : energySpace Ω (v T)) (x : Plane) :
    mass (rescaled Ω v T 0 1) ((Real.sqrt T)⁻¹ • x) 1 =
      overBall (fun y => ‖Ω.indicator (v T) y‖^2) (Real.sqrt T) x := by
  let r := Real.sqrt T
  have hr : 0 < r := Real.sqrt_pos.mpr ht
  let f := Ω.indicator (v T)
  have hi : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict ho.nullMeasurableSet).mpr hv.1
  have hf : AEStronglyMeasurable (fun y => f (r • y)) volume :=
    hi.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume hr.ne')
  have heq : rescaled Ω v T 0 1 = (fun y => r • f (r • y)) := by
    funext y
    simp [rescaled,r,f]
  have hrf : AEStronglyMeasurable (fun y => r • f (r • y)) volume := hf.const_smul r
  rw [heq, mass_integral hrf]
  have hnorm : (fun y => ‖r • f (r • y)‖^2) = fun y => r^2 * ‖f (r • y)‖^2 := by
    funext y
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos hr,mul_pow]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  have hball : r • ball (r⁻¹ • x) 1 = ball x r := by
    rw [smul_ball hr.ne',smul_inv_smul₀ hr.ne',Real.norm_eq_abs,abs_of_pos hr,mul_one]
  rw [hnorm, integral_const_mul,
    Measure.setIntegral_comp_smul_of_pos volume (fun z => ‖f z‖^2) _ hr,
    hdim, hball, smul_eq_mul, mul_inv_cancel_left₀ (by positivity : r^2 ≠ 0)]
  rfl

end ExteriorFlow
