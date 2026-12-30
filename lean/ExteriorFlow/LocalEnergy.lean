-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Scaling
public import ExteriorFlow.NoSlip

/-! # Preventing loss of the fourth norm without local mass -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma summed_estimate {Ω : Region} (ho : IsOpen Ω) {T C B : ℝ} (ht : 0 < T)
    {v : PathField} (hv : formSpace Ω (v T)) (h4 : MemLp (v T) 4 (volume.restrict Ω))
    (hc : 0 < C)
    (hl : ∀ (f : Field) (G : Plane → Matrix2), MemLp f 2 volume →
      MemLp f 4 volume → weakJac univ f G →
      ∀ x R, 0 < R → overBall (fun y => ‖f y‖^4) R x ≤
        C * overBall (fun y => ‖f y‖^2) R x *
          (overBall (fun y => ‖G y‖^2) R x + overBall (fun y => ‖f y‖^2) R x / R^2))
    (hb : ∀ x, mass (rescaled Ω v T 0 1) x 1 ≤ B) :
    size Ω 4 (v T) ^ 4 ≤ C * B * (enstrophy Ω v T + energy Ω v T / T) := by
  have hΩ := ho.measurableSet
  have h2 := hv.1.1
  have hg := (grad_of_exists hv.2.1).1
  have h2' := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr h2
  have h4' := (memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr h4
  obtain ⟨hfi,hfe⟩ := integral_extended_power hΩ (p := 4) (by decide) (by norm_num; exact h4)
    (f := v T)
  obtain ⟨hgi,hge⟩ := integral_extended_power hΩ (p := 2) (by decide) (by norm_num; exact hg)
    (f := grad Ω (v T))
  obtain ⟨hji,hje⟩ := integral_extended_power hΩ (p := 2) (by decide) (by norm_num; exact h2)
    (f := v T)
  norm_num at hfe hge hje
  unfold enstrophy energy
  rw [← hfe,← hge,← hje]
  have hR := Real.sqrt_pos.mpr ht
  have hh := local_to_global (C := C*B) hR hfi hgi hji (by
    intro x
    have hmass := (scaled_mass hΩ ht hv.1 x).symm.le.trans (hb _)
    apply (hl _ _ h2' h4' hv.2.2 x _ hR).trans
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmass hc.le)
    unfold overBall
    exact add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
      (div_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _)))
  rw [Real.sq_sqrt ht.le] at hh
  exact hh

theorem local_interpolation_of_bounded {Ω : Region} {v : PathField} (ho : IsOpen Ω)
    (hl : BallInterpolation) (hx : ∀ t > 0, formSpace Ω (v t))
    (h4 : ∀ t ≥ 1, MemLp (v t) 4 (volume.restrict Ω))
    (hb : Bounded Ω v) : LocalInterpolation Ω v := by
  obtain ⟨C,hC,hball⟩ := hl
  obtain ⟨K,hK,hv,hg⟩ := hb
  refine ⟨C*(K+K^2),by positivity,?_⟩
  intro T ht B hB hmass
  have hT : 0 < T := by linarith
  have hh := summed_estimate ho hT (hx T hT) (h4 T ht) hC hball hmass
  have he : energy Ω v T ≤ K^2 :=
    pow_le_pow_left₀ (size_nonneg _ _ _) (hv T hT.le) 2
  have hpow : (T^((1:ℝ)/4))^4 = T := by
    rw [← Real.rpow_mul_natCast hT.le]
    norm_num
  unfold fourth
  rw [mul_pow,hpow]
  calc
    _ ≤ T * (C * B * (enstrophy Ω v T + energy Ω v T / T)) :=
      mul_le_mul_of_nonneg_left hh hT.le
    _ = C * B * (T*enstrophy Ω v T + energy Ω v T) := by field_simp
    _ ≤ C * B * (K + K^2) := mul_le_mul_of_nonneg_left (add_le_add (hg T ht) he) (by positivity)
    _ = _ := by ring

end ExteriorFlow
