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
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.BallBounds
public import ExteriorFlow.BallAveraging
public import ExteriorFlow.Scaling
public import ExteriorFlow.ChangeVariables
public import ExteriorFlow.TransportGradient
public import ExteriorFlow.NoSlip
public import ExteriorFlow.FormSub
public import ExteriorFlow.CompactJac
public import ExteriorFlow.TestForm
public import ExteriorFlow.FixedTests

/-! # The rescaled velocity paired with a fixed test -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem paired_lift {Ω : Region} (ho : MeasurableSet Ω)
    {r : ℝ} (hr : 0 < r) (z : Plane) (v ψ : Field) :
    dotIntegral Ω v (liftedTest r z ψ) =
      dotIntegral univ (zoomField r z (Ω.indicator v)) ψ := by
  let f : Plane → ℝ := fun y =>
    inner ℝ (Ω.indicator v y) (liftedTest r z ψ y)
  have hf : dotIntegral Ω v (liftedTest r z ψ) = ∫ y, f y := by
    unfold dotIntegral
    rw [← integral_indicator ho]
    apply integral_congr_ae
    filter_upwards with y
    by_cases hy : y ∈ Ω <;> simp [f, Set.indicator, hy]
  rw [hf]
  unfold dotIntegral
  rw [Measure.restrict_univ]
  calc
    (∫ y, f y) = r^2 * (∫ x, f (stretch r z x)) := by
      rw [integral_stretch hr z f, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero 2 hr.ne'), one_mul]
    _ = ∫ x, inner ℝ (zoomField r z (Ω.indicator v) x) (ψ x) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with x
      dsimp only [f, zoomField]
      rw [lifted_value hr, inner_smul_right, real_inner_smul_left,
        ← mul_assoc, sq, mul_assoc r r r⁻¹, mul_inv_cancel₀ hr.ne', mul_one]

private theorem lift_matrix_integral_sq {F : Plane → Matrix2}
    (hF : MemLp F 2 volume) :
    (∫ x, ‖F x‖ ^ 2) = size univ 2 F ^ 2 := by
  have h := integral_extended_power (Ω := univ) (f := F) (p := 2)
    isOpen_univ.measurableSet (by decide) (by simpa using hF)
  simpa using h.2

private theorem lift_matrix_size_smul {r : ℝ} (hr : 0 < r)
    {F G : Plane → Matrix2} (hF : MemLp F 2 volume)
    (hG : MemLp G 2 (volume.restrict (univ : Region)))
    (heq : r • F =ᵐ[volume.restrict (univ : Region)] G) :
    r * size univ 2 F = size univ 2 G := by
  have hG' : MemLp G 2 volume := by
    simpa only [Measure.restrict_univ] using hG
  have heq' : r • F =ᵐ[volume] G := by
    simpa only [Measure.restrict_univ] using heq
  have hs : (r * size univ 2 F) ^ 2 = size univ 2 G ^ 2 := by
    rw [mul_pow, ← lift_matrix_integral_sq hF,
      ← lift_matrix_integral_sq hG', ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [heq'] with x hx
    rw [← hx, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, mul_pow]
  have hs' := congrArg Real.sqrt hs
  rw [Real.sqrt_sq (mul_nonneg hr.le (size_nonneg univ 2 F)),
    Real.sqrt_sq (size_nonneg univ 2 G)] at hs'
  exact hs'

theorem lift_size {Ω : Region} (ho : IsOpen Ω) {r : ℝ} (hr : 0 < r)
    (z : Plane) {ψ : Field} (hp : test univ ψ) (h : test Ω (liftedTest r z ψ)) :
    size Ω 2 (liftedTest r z ψ) = size univ 2 ψ ∧
    r * size Ω 2 (grad Ω (liftedTest r z ψ)) = size univ 2 (grad univ ψ) := by
  have hl := (test_formSpace ho h).1
  have hp' := (test_formSpace isOpen_univ hp).1
  have hzero : Ω.indicator (liftedTest r z ψ) = liftedTest r z ψ := by
    funext x
    by_cases hx : x ∈ Ω
    · exact Set.indicator_of_mem hx _
    · rw [Set.indicator_of_notMem hx]
      symm
      by_contra hne
      have hs : x ∈ Function.support (liftedTest r z ψ) := hne
      exact hx (h.2.2.1 (subset_closure hs))
  constructor
  · have hm : MemLp ψ 2 volume := by
      simpa only [Measure.restrict_univ] using hp'.1.1
    have hext := extension_norm ho.measurableSet hl.1.1
    rw [hzero] at hext
    exact hext.symm.trans (stretch_l2 (inv_pos.mpr hr) (-(r • z)) hm).2
  · let G := Ω.indicator (grad Ω (liftedTest r z ψ))
    have hj : weakJac univ (Ω.indicator (liftedTest r z ψ)) G := hl.2.2
    have hz : zoomField r z (Ω.indicator (liftedTest r z ψ)) = ψ := by
      rw [hzero]
      funext x
      unfold zoomField
      rw [lifted_value hr, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hjz := zoom_jac hr z hj
    rw [hz] at hjz
    have hgp := grad_of_exists hp'.2.1
    have heq := weakJac_unique isOpen_univ hjz hgp
    have hG : MemLp G 2 volume := by
      simpa only [Measure.restrict_univ] using hj.1
    obtain ⟨hmem, hsize⟩ := stretch_l2 hr z hG
    have hext : size univ 2 G = size Ω 2 (grad Ω (liftedTest r z ψ)) :=
      extension_norm ho.measurableSet (grad_of_exists hl.2.1).1
    rw [← hext, ← hsize]
    exact lift_matrix_size_smul hr hmem hgp.1 heq

end ExteriorFlow
