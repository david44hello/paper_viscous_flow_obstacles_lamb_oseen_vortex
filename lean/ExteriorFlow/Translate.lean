-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.Stokes
public import ExteriorFlow.Mass
public import ExteriorFlow.Trace
public import ExteriorFlow.WeakTraceLimit
public import ExteriorFlow.Limits

/-! # Translation of local mass under the rescaled spatial shift -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem measurePreserving_translate_ball (a b : Plane) :
    MeasurePreserving (fun y : Plane => y + b)
      (volume.restrict (Metric.ball a 1))
      (volume.restrict (Metric.ball (a + b) 1)) := by
  have h : MeasurePreserving (fun y : Plane => y + b) volume volume :=
    measurePreserving_add_right volume b
  have hp : (fun y : Plane => y + b) ⁻¹' Metric.ball (a + b) 1 =
      Metric.ball a 1 := by
    ext y
    have hd : y + b - (a + b) = y - a := by abel
    simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, hd]
  refine ⟨h.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply h.measurable hs,
    Measure.restrict_apply (h.measurable hs), Measure.restrict_apply hs,
    ← hp, ← Set.preimage_inter,
    ← Measure.map_apply h.measurable (hs.inter Metric.isOpen_ball.measurableSet),
    h.map_eq]

private theorem lpNorm_translate_ball (f : Field) (p : ENNReal) (x : Plane) :
    lpNorm (f ∘ fun y : Plane => y + x) p
        (volume.restrict (Metric.ball (0 : Plane) 1)) =
      lpNorm f p (volume.restrict (Metric.ball x 1)) := by
  let μ : Measure Plane := volume.restrict (Metric.ball (0 : Plane) 1)
  let ν : Measure Plane := volume.restrict (Metric.ball x 1)
  have h : MeasurePreserving (fun y : Plane => y + x) μ ν := by
    simpa only [μ, ν, zero_add] using measurePreserving_translate_ball 0 x
  have h' : MeasurePreserving (fun y : Plane => y + -x) ν μ := by
    simpa only [μ, ν, add_neg_cancel] using measurePreserving_translate_ball x (-x)
  let e : Plane ≃ᵐ Plane :=
    { toFun := fun y => y + x
      invFun := fun y => y + -x
      left_inv := by
        intro y
        simp [add_assoc]
      right_inv := by
        intro y
        simp [add_assoc]
      measurable_toFun := h.measurable
      measurable_invFun := h'.measurable }
  have hpush : Measure.map e μ = ν := h.map_eq
  have he : eLpNorm (f ∘ fun y : Plane => y + x) p μ = eLpNorm f p ν := by
    change eLpNorm (f ∘ e) p μ = eLpNorm f p ν
    rw [← hpush]
    symm
    apply e.measurableEmbedding.eLpNorm_map_measure
  change lpNorm (f ∘ fun y : Plane => y + x) p μ = lpNorm f p ν
  simp only [lpNorm, he]

theorem mass_translate {Ω : Region} {v : PathField} (T : ℝ) (x : Plane) :
    mass (rescaled Ω v T 0 1) x 1 = mass (rescaled Ω v T x 1) 0 1 := by
  have heq : rescaled Ω v T x 1 =
      (rescaled Ω v T 0 1) ∘ (fun y : Plane => y + x) := by
    funext y
    simp [rescaled]
  unfold mass size
  rw [heq, lpNorm_translate_ball]

theorem mass_mono {f : Field} {x : Plane} {R : ℝ}
    (hi : MemLp f 2 (volume.restrict (Metric.ball 0 (R+1)))) (hx : ‖x‖ ≤ R) :
    mass f x 1 ≤ mass f 0 (R+1) := by
  have hs : Metric.ball x 1 ⊆ Metric.ball (0 : Plane) (R+1) := by
    intro y hy
    rw [Metric.mem_ball] at hy ⊢
    have hdist : dist x 0 ≤ R := by simpa using hx
    exact (dist_triangle y x 0).trans_lt (by linarith)
  have hμ : volume.restrict (Metric.ball x 1) ≤
      volume.restrict (Metric.ball (0 : Plane) (R+1)) :=
    Measure.restrict_mono hs le_rfl
  have he : eLpNorm f 2 (volume.restrict (Metric.ball x 1)) ≤
      eLpNorm f 2 (volume.restrict (Metric.ball (0 : Plane) (R+1))) := by
    apply eLpNorm_mono_measure
    exact hμ
  have hfin : eLpNorm f 2 (volume.restrict (Metric.ball (0 : Plane) (R+1))) ≠ ⊤ := by
    exact hi.eLpNorm_ne_top
  have hsize : size (Metric.ball x 1) 2 f ≤
      size (Metric.ball (0 : Plane) (R+1)) 2 f := by
    have hp : ENNReal.ofReal 2 = 2 := by norm_num
    unfold size
    rw [hp]
    simpa only [lpNorm] using ENNReal.toReal_mono hfin he
  exact pow_le_pow_left₀ (size_nonneg _ _ _) hsize 2

end ExteriorFlow
