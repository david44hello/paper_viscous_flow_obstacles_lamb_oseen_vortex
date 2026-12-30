-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.WeakLaplacian
public import ExteriorFlow.LiftLap
public import ExteriorFlow.LiftStress
public import ExteriorFlow.LiftPair
public import ExteriorFlow.ScaleInterval
public import ExteriorFlow.EnergySetup

/-! # The weak equation on fixed test functions in the moving frame -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A T : ℝ} {v₀ : Field} {v : PathField}

def momentum (u ψ : Field) : ℝ :=
  dotIntegral univ (quadratic u) (jac ψ) + dotIntegral univ u (lapTest ψ)

theorem laplacian_lift_pair (ho : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) (z : Plane) (u : Field) {ψ : Field} (hp : test univ ψ) :
    r^2 * dotIntegral Ω u (lapTest (liftedTest r z ψ)) =
      dotIntegral univ (zoomField r z (Ω.indicator u)) (lapTest ψ) := by
  have he : lapTest (liftedTest r z ψ) = (r⁻¹)^2 • liftedTest r z (lapTest ψ) := by
    funext y
    obtain ⟨x,rfl⟩ : ∃ x, stretch r z x = y :=
      ⟨r⁻¹ • y - z,by simp [stretch,smul_inv_smul₀ hr.ne']⟩
    rw [lift_laplacian hr z hp, Pi.smul_apply,lifted_value hr,smul_smul,← pow_succ]
  rw [he, ← paired_lift ho hr]
  unfold dotIntegral
  simp only [Pi.smul_apply,real_inner_smul_right,integral_const_mul]
  rw [← mul_assoc,← mul_pow,mul_inv_cancel₀ hr.ne',one_pow,one_mul]

theorem local_of_four {u : Field} (hu : MemLp u 4 volume) : localL2 u := by
  intro R _
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0:Plane) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (hu.mono_measure Measure.restrict_le_self).mono_exponent (by norm_num)

theorem full_velocity_data (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hl : Ladyzhenskaya Ω)
    (hreg : ∀ t > 0, formSpace Ω (v t)) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    localL2 (Ω.indicator (velocity χ α v r)) ∧ ∃ G, weakJac Ω (velocity χ α v r) G := by
  obtain ⟨_,_,h⟩ := hl
  have hx := hreg _ hr
  have hv := (h _ hx).1
  have hb := (ha.local_fourth r hr.le).1.const_smul α
  have hs := smooth_truncated hχ hr.le
  have hj : MemLp (jac (α • truncated χ r)) 2 (volume.restrict Ω) := by
    rw [jac_smul hs]
    exact (ha.gradient r hr.le).1.const_smul α
  exact ⟨local_of_four ((memLp_indicator_iff_restrict ho.measurableSet.nullMeasurableSet).mpr
    (hb.add hv)), _, smooth_sum_weakJac hx.1.1 hx.2.1 (hs.const_smul α) hj⟩

theorem scaled_equation (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hl : Ladyzhenskaya Ω) (hv : Solution Ω χ α v₀ v)
    (hreg : ∀ t > 0, formSpace Ω (v t)) (hT : 0 < T) {z : Plane} {ψ : Field}
    (hp : test univ ψ) (hφ : test Ω (liftedTest (Real.sqrt T) z ψ))
    {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    let U := rescaled Ω (velocity χ α v) T z
    IntervalIntegrable (fun r => momentum (U r) ψ) volume s t ∧
    dotIntegral univ (U t) ψ - dotIntegral univ (U s) ψ = ∫ r in s..t, momentum (U r) ψ := by
  intro U
  have hr := Real.sqrt_pos.mpr hT
  have ht := hs.trans_le hst
  let φ := liftedTest (Real.sqrt T) z ψ
  let u := velocity χ α v
  let f := fun r => dotIntegral Ω (quadratic (u r)) (jac φ) -
    dotIntegral Ω (grad Ω (u r)) (jac φ)
  obtain ⟨hi,he⟩ := hv.equation.2 φ hφ (T*s) (show 0 ≤ T*s by positivity)
    (T*t) (show 0 ≤ T*t by positivity) (mul_le_mul_of_nonneg_left hst hT.le)
  have hid (r : ℝ) (hr' : r ∈ Icc s t) : momentum (U r) ψ = T * f (T*r) := by
    obtain ⟨hm,hg⟩ := full_velocity_data ho hχ ha hl hreg α
      (mul_pos hT (hs.trans_le hr'.1))
    have h₁ := lifted_stress_pair ho.measurableSet hr z (u (T*r)) hp
    have h₂ := laplacian_lift_pair ho.measurableSet hr z (u (T*r)) hp
    rw [Real.sq_sqrt hT.le] at h₁ h₂
    have heq : dotIntegral Ω (grad Ω (u (T*r))) (jac φ) =
        -dotIntegral Ω (u (T*r)) (lapTest φ) := weak_lap_test ho hm hφ hg
    dsimp only [f]
    rw [heq,sub_neg_eq_add,mul_add]
    exact (congrArg₂ (· + ·) h₁ h₂).symm
  obtain ⟨hin,hid'⟩ := rescale_weak_interval (f := f) hst hT hi hid
  refine ⟨hin,?_⟩
  rw [hid']
  exact (congrArg₂ (· - ·) (paired_lift ho.measurableSet hr z (u (T*t)) ψ)
    (paired_lift ho.measurableSet hr z (u (T*s)) ψ)).symm.trans he

end ExteriorFlow
