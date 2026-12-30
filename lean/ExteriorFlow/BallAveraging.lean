-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.BallBounds

/-! # Integrate local estimates over all centers -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open Metric

/-- Integrating over every center avoids the choice of a discrete cover. -/
theorem integrate_centers {f : Plane → ℝ} (hf : Integrable f volume)
    {R : ℝ} (hR : 0 < R) :
    Integrable (overBall f R) volume ∧
    (∫ x, overBall f R x) = R^2 * Real.pi * ∫ z, f z := by
  let μ : Measure Plane := volume
  let D := {p : Plane × Plane | dist p.2 p.1 < R}
  let G := fun p : Plane × Plane => D.indicator (fun q => f q.2) p
  have hx (x : Plane) : (fun z => G (x,z)) = (ball x R).indicator f := by
    funext z
    simp [G,D,Set.indicator,Metric.mem_ball]
  have hz (z : Plane) :
      (fun x => G (x,z)) = (ball z R).indicator (fun _ => f z) := by
    funext x
    simp [G,D,Set.indicator,Metric.mem_ball,dist_comm z x]
  have hm : MeasurableSet D := measurableSet_lt (by fun_prop) measurable_const
  have ha : AEStronglyMeasurable G (μ.prod μ) :=
    hf.aestronglyMeasurable.comp_snd.indicator hm
  have hslice (z : Plane) : (∫ x, G (x,z)) = R^2 * Real.pi * f z := by
    rw [hz z,integral_indicator measurableSet_ball,setIntegral_const,ball_area z hR.le,smul_eq_mul]
  have hnorm (z : Plane) : (∫ x, ‖G (x,z)‖) = R^2 * Real.pi * |f z| := by
    simp only [show ∀ x, G (x,z) = (ball z R).indicator (fun _ => f z) x from
      fun x => congrFun (hz z) x, norm_indicator_eq_indicator_norm,Real.norm_eq_abs]
    rw [integral_indicator measurableSet_ball,setIntegral_const,ball_area z hR.le,smul_eq_mul]
  have hi : Integrable G (μ.prod μ) := by
    refine (integrable_prod_iff' ha).2 ⟨Eventually.of_forall ?_,?_⟩
    · intro z
      rw [hz z,integrable_indicator_iff measurableSet_ball]
      exact integrableOn_const measure_ball_lt_top.ne
    · dsimp only [μ]
      simp_rw [hnorm]
      exact hf.abs.const_mul _
  have heq : overBall f R = fun x => ∫ z, G (x,z) := by
    funext x
    rw [hx x, integral_indicator measurableSet_ball]
    rfl
  rw [heq]
  refine ⟨hi.integral_prod_left,?_⟩
  rw [integral_integral_swap (f := fun x z => G (x,z)) hi]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall hslice)

/-- An L⁴ estimate on each ball, integrated at a fixed radius. -/
theorem local_to_global {f g j : Plane → ℝ} {R C : ℝ} (hr : 0 < R)
    (hf : Integrable f volume) (hg : Integrable g volume) (hj : Integrable j volume)
    (h : ∀ x, overBall f R x ≤ C * (overBall g R x + overBall j R x / R^2)) :
    (∫ x, f x) ≤ C * ((∫ x, g x) + (∫ x, j x) / R^2) := by
  obtain ⟨fi,fe⟩ := integrate_centers hf hr
  obtain ⟨gi,ge⟩ := integrate_centers hg hr
  obtain ⟨ji,je⟩ := integrate_centers hj hr
  have hi : Integrable (fun x => C * (overBall g R x + overBall j R x / R^2)) volume :=
    (gi.add (ji.div_const _)).const_mul _
  have hh := integral_mono fi hi h
  rw [fe, integral_const_mul, integral_add gi (ji.div_const _), integral_div, ge, je] at hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < R^2 * Real.pi)
  exact hh.trans_eq (by ring)

end ExteriorFlow
