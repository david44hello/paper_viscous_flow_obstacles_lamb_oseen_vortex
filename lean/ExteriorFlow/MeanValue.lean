-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.BiotBounds
public import ExteriorFlow.Pairing
public import ExteriorFlow.SmoothVortex

/-! # Vanishing of the harmonic remainder at large radii -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open Metric

/-- Ball mass of a finite-energy vector field grows at most linearly.
Young's inequality at scale R suffices. -/
theorem finite_energy_mass {u : Field} (hu : energySpace univ u)
    (x : Plane) {R : ℝ} (hR : 0 < R) :
    IntegrableOn u (ball x R) volume ∧
    (∫ z in ball x R, ‖u z‖) ≤ (size univ 2 u ^ 2 + Real.pi) * R := by
  have h2 := hu.1
  rw [Measure.restrict_univ] at h2
  have hi := (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).mp h2
  have hj : IntegrableOn u (ball x R) volume :=
    by
      have : IsFiniteMeasure (volume.restrict (ball x R)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
      exact (h2.mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have heq : (∫ z, ‖u z‖^2) = size univ 2 u ^ 2 := by
    have h := dotIntegral_eq_inner hu.1 hu.1
    rw [real_inner_self_eq_norm_sq,norm_toLp_eq_size hu.1] at h
    simpa only [dotIntegral,real_inner_self_eq_norm_sq,Measure.restrict_univ] using h
  have hc : IntegrableOn (fun _ : Plane => R⁻¹) (ball x R) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hb := setIntegral_le_integral (s := ball x R) hi
    (Eventually.of_forall (fun _ => sq_nonneg _))
  rw [heq] at hb
  have hp (z : Plane) : ‖u z‖ ≤ R * ‖u z‖^2 + R⁻¹ := by
    apply le_of_mul_le_mul_left _ hR
    rw [mul_add,mul_inv_cancel₀ hR.ne']
    nlinarith [sq_nonneg (R * ‖u z‖ - 1)]
  refine ⟨hj,?_⟩
  calc
    _ ≤ ∫ z in ball x R, R * ‖u z‖^2 + R⁻¹ :=
      integral_mono hj.norm ((hi.integrableOn.const_mul R).add hc) hp
    _ ≤ _ := by
      rw [integral_add (hi.integrableOn.const_mul R) hc, integral_const_mul, setIntegral_const,
        ball_area x hR.le, smul_eq_mul, show R^2 * Real.pi * R⁻¹ = Real.pi * R by field_simp]
      linarith only [mul_le_mul_of_nonneg_left hb hR.le]

theorem vortex_mass (x : Plane) {t R : ℝ} (ht : 0 < t) (hR : 0 < R) :
    IntegrableOn (oseen t) (ball x R) volume ∧
    (∫ z in ball x R, ‖oseen t z‖) ≤ 3 * Real.pi * R := by
  obtain ⟨hi,hb⟩ := inverse_radius_integral x 0 hR
  simp only [sub_zero] at hi hb
  have hj := hi.mono' (smooth_oseen t ht).continuous.aestronglyMeasurable
    (Eventually.of_forall (vortex_tail ht))
  exact ⟨hj,(integral_mono hj.norm hi (vortex_tail ht)).trans hb⟩

theorem equal_of_mean_difference {β : ℝ} {t : ℝ} (ht : 0 < t)
    {V : PathField} (hv : energySpace univ (V t)) {ω : Plane → ℝ}
    (hw : Integrable ω volume)
    (hm : MeanDifference (planeVelocity β V t) (biot ω)) :
    planeVelocity β V t =ᵐ[volume] biot ω := by
  let C := |β| * (3*Real.pi) + (size univ 2 (V t) ^ 2 + Real.pi) +
    (∫ y, |ω y|) * (3*Real.pi)
  filter_upwards [hm] with x hx
  by_contra hne
  have hd : 0 < Real.pi * ‖planeVelocity β V t x - biot ω x‖ :=
    mul_pos Real.pi_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (C / (Real.pi * ‖planeVelocity β V t x - biot ω x‖)))
  have hn0 : 0 < (n:ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
  have hnat : 0 < n := by exact_mod_cast hn0
  have hsmall := (div_lt_iff₀ hd).mp ((le_max_right _ _).trans_lt hn)
  obtain ⟨hV,hV'⟩ := finite_energy_mass hv x hn0
  obtain ⟨hB,hB'⟩ := biot_mass hw x hn0
  obtain ⟨hG,hG'⟩ := vortex_mass x ht hn0
  have hnorm := congrArg norm (hx n hnat)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at hnorm
  have hle : ‖∫ z in ball x (n:ℝ), planeVelocity β V t z - biot ω z‖ ≤ C*n := by
    change ‖∫ z in ball x (n:ℝ), (β • oseen t + V t) z - biot ω z‖ ≤ C*n
    rw [integral_sub ((hG.smul β).add hV) hB]
    simp only [Pi.add_apply]
    rw [integral_add (hG.smul β) hV]
    simp only [Pi.smul_apply, integral_smul]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_add_le _ _) (norm_integral_le_integral_norm _)).trans
    rw [norm_smul, Real.norm_eq_abs]
    have hU := mul_le_mul_of_nonneg_left
      ((norm_integral_le_integral_norm _).trans hG') (abs_nonneg β)
    have hV₂ := (norm_integral_le_integral_norm _).trans hV'
    unfold C
    linarith only [hU,hV₂,hB']
  linarith only [hnorm,hle,mul_lt_mul_of_pos_right hsmall hn0]

end ExteriorFlow
