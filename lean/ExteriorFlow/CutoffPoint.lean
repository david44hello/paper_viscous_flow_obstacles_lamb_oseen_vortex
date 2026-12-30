-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.SmoothVortex
public import ExteriorFlow.Plane
public import ExteriorFlow.VortexBound

/-! # Partial derivatives of the Oseen velocity away from the center -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem plane_norm_sq (x : Plane) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

private theorem plane_coord_bound (x : Plane) (i : Fin 2) :
    |x i| ≤ ‖x‖ := by
  have h : x i ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [plane_norm_sq]
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  exact le_of_sq_le_sq (by rw [sq_abs]; exact h) (norm_nonneg x)

private theorem basis_coord (j k : Fin 2) :
    basis j k = if k = j then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> rfl

private theorem plane_basis_norm (j : Fin 2) : ‖basis j‖ = 1 := by
  have h : ‖basis j‖ ^ 2 = 1 := by
    rw [plane_norm_sq]
    fin_cases j <;> norm_num [basis_coord]
  nlinarith [norm_nonneg (basis j)]

private theorem rotated_coord_bound (x : Plane) (i : Fin 2) :
    |rotate x i| ≤ ‖x‖ := by
  fin_cases i
  · change |-x 1| ≤ ‖x‖
    rw [abs_neg]
    exact plane_coord_bound x 1
  · change |x 0| ≤ ‖x‖
    exact plane_coord_bound x 0

private theorem rotate_line (x v : Plane) (s : ℝ) :
    rotate (x + s • v) = rotate x + s • rotate v := by
  ext k
  fin_cases k
  · change -(x 1 + s * v 1) = -x 1 + s * (-v 1)
    ring
  · rfl

private theorem norm_sq_line (x : Plane) (j : Fin 2) (s : ℝ) :
    ‖x + s • basis j‖ ^ 2 = ‖x‖ ^ 2 + 2 * x j * s + s ^ 2 := by
  rw [plane_norm_sq, plane_norm_sq]
  change (x 0 + s * basis j 0) ^ 2 + (x 1 + s * basis j 1) ^ 2 = _
  have hj : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  rcases hj j with rfl | rfl <;> norm_num [basis_coord] <;> ring

private theorem plane_line_deriv (x v : Plane) :
    HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  have h : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id _
  simpa only [one_smul] using (h.smul_const v).const_add x

private theorem norm_sq_line_deriv (x : Plane) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => ‖x + s • basis j‖ ^ 2) (2 * x j) 0 := by
  simp only [norm_sq_line]
  have h : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id _
  have hsum := ((h.const_mul (2 * x j)).const_add (‖x‖ ^ 2)).add (h.mul h)
  have hfun :
      ((fun s : ℝ => ‖x‖ ^ 2 + 2 * x j * s) +
        (fun s : ℝ => s) * (fun s : ℝ => s)) =
      (fun s : ℝ => ‖x‖ ^ 2 + 2 * x j * s + s ^ 2) := by
    funext s
    simp only [Pi.add_apply, Pi.mul_apply, pow_two]
  rw [hfun] at hsum
  simpa only [mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
    using hsum

private def radialFactor (t q : ℝ) : ℝ :=
  (1 - Real.exp (-q / (4 * t))) / (2 * Real.pi * q)

private def radialSlope (t q d : ℝ) : ℝ :=
  ((-(Real.exp (-q / (4 * t)) * (-d / (4 * t)))) * (2 * Real.pi * q) -
    (1 - Real.exp (-q / (4 * t))) * (2 * Real.pi * d)) /
    (2 * Real.pi * q) ^ 2

private theorem radial_exp_le_one (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 0 < q) :
    Real.exp (-q / (4 * t)) ≤ 1 := by
  calc
    _ ≤ Real.exp 0 := Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) (by positivity))
    _ = 1 := Real.exp_zero

private theorem radial_factor_bound (t : ℝ) (ht : 0 < t) (q : ℝ) (hq : 0 < q) :
    |radialFactor t q| ≤ 1 / (8 * Real.pi * t) := by
  have hπ := Real.pi_pos
  have he := radial_exp_le_one t ht q hq
  have hnum : 1 - Real.exp (-q / (4 * t)) ≤ q / (4 * t) := by
    have h := Real.add_one_le_exp (-q / (4 * t))
    rw [neg_div] at h
    rw [neg_div]
    linarith
  unfold radialFactor
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) (by positivity))]
  calc
    _ ≤ (q / (4 * t)) / (2 * Real.pi * q) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (8 * Real.pi * t) := by
      field_simp; ring

private theorem radial_slope_identity (t : ℝ) (ht : 0 < t)
    (q : ℝ) (hq : 0 < q) (d : ℝ) :
    radialSlope t q d =
      (Real.exp (-q / (4 * t)) / (8 * Real.pi * t) - radialFactor t q) * d / q := by
  have hπ := Real.pi_pos
  unfold radialSlope radialFactor
  field_simp; ring

private theorem radial_slope_bound (t : ℝ) (ht : 0 < t)
    (r : ℝ) (hr : 0 < r) (d : ℝ) (hd : |d| ≤ 2 * r) :
    |radialSlope t (r ^ 2) d| * r ≤ 4 / (8 * Real.pi * t) := by
  have hπ := Real.pi_pos
  have hq : 0 < r ^ 2 := by positivity
  have he : |Real.exp (-(r ^ 2) / (4 * t)) / (8 * Real.pi * t)| ≤
      1 / (8 * Real.pi * t) := by
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (radial_exp_le_one t ht _ hq) (by positivity)
  have ha := radial_factor_bound t ht (r ^ 2) hq
  have hdiff :
      |Real.exp (-(r ^ 2) / (4 * t)) / (8 * Real.pi * t) -
        radialFactor t (r ^ 2)| ≤
        1 / (8 * Real.pi * t) + 1 / (8 * Real.pi * t) := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans (add_le_add he ?_)
    rw [abs_neg]
    exact ha
  rw [radial_slope_identity t ht _ hq, abs_div, abs_mul, abs_of_pos hq]
  calc
    _ ≤ ((1 / (8 * Real.pi * t) + 1 / (8 * Real.pi * t)) * (2 * r) /
        r ^ 2) * r := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right
          (mul_le_mul hdiff hd (abs_nonneg _) (by positivity)) hq.le) hr.le
    _ = 4 / (8 * Real.pi * t) := by
      field_simp; ring

private theorem radial_factor_deriv (t : ℝ) {q : ℝ → ℝ} {d : ℝ}
    (hq : HasDerivAt q d 0) (hq0 : 0 < q 0) :
    HasDerivAt (fun s => radialFactor t (q s)) (radialSlope t (q 0) d) 0 := by
  have hπ := Real.pi_pos
  have hz : HasDerivAt (fun s => -q s / (4 * t)) (-d / (4 * t)) 0 :=
    hq.neg.div_const _
  have he : HasDerivAt (fun s => Real.exp (-q s / (4 * t)))
      (Real.exp (-q 0 / (4 * t)) * (-d / (4 * t))) 0 := by
    have hc : HasDerivAt (Real.exp ∘ (fun s => -q s / (4 * t)))
        (Real.exp (-q 0 / (4 * t)) * (-d / (4 * t))) 0 :=
      (Real.hasDerivAt_exp (-q 0 / (4 * t))).comp 0 hz
    rw [Function.comp_def] at hc
    exact hc
  have hn : HasDerivAt (fun s => 1 - Real.exp (-q s / (4 * t)))
      (-(Real.exp (-q 0 / (4 * t)) * (-d / (4 * t)))) 0 :=
    he.const_sub 1
  have hden : HasDerivAt (fun s => 2 * Real.pi * q s) (2 * Real.pi * d) 0 :=
    hq.const_mul _
  have hne : 2 * Real.pi * q 0 ≠ 0 := by positivity
  have hquot := hn.div hden hne
  have hfun :
      ((fun s : ℝ => 1 - Real.exp (-q s / (4 * t))) /
        (fun s : ℝ => 2 * Real.pi * q s)) =
      (fun s : ℝ => radialFactor t (q s)) := by
    funext s
    rfl
  rw [hfun] at hquot
  simpa only [radialSlope, mul_comm, pow_two] using hquot

private theorem oseen_line_deriv (t : ℝ) (x : Plane) (hx : x ≠ 0) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => oseen t (x + s • basis j))
      (radialFactor t (‖x‖ ^ 2) • rotate (basis j) +
        radialSlope t (‖x‖ ^ 2) (2 * x j) • rotate x) 0 := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hq0 : 0 < ‖x + (0 : ℝ) • basis j‖ ^ 2 := by
    rw [zero_smul, add_zero]
    positivity
  have ha : HasDerivAt
      (fun s : ℝ => radialFactor t (‖x + s • basis j‖ ^ 2))
      (radialSlope t (‖x‖ ^ 2) (2 * x j)) 0 := by
    simpa only [zero_smul, add_zero] using
      radial_factor_deriv t (norm_sq_line_deriv x j) hq0
  have hJ : HasDerivAt (fun s : ℝ => rotate (x + s • basis j))
      (rotate (basis j)) 0 := by
    simp only [rotate_line]
    exact plane_line_deriv (rotate x) (rotate (basis j))
  have hprod := ha.smul hJ
  have hfun :
      ((fun s : ℝ => radialFactor t (‖x + s • basis j‖ ^ 2)) •
        (fun s : ℝ => rotate (x + s • basis j))) =
      (fun s : ℝ => oseen t (x + s • basis j)) := by
    funext s
    rfl
  rw [hfun] at hprod
  simpa only [zero_smul, add_zero, zero_add, add_comm] using hprod

private theorem oseen_line_component_bound (t : ℝ) (ht : 0 < t)
    (x : Plane) (hx : x ≠ 0) (i j : Fin 2) :
    |radialFactor t (‖x‖ ^ 2) * rotate (basis j) i +
      radialSlope t (‖x‖ ^ 2) (2 * x j) * rotate x i| ≤
        5 / (8 * Real.pi * t) := by
  have hπ := Real.pi_pos
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have ha := radial_factor_bound t ht (‖x‖ ^ 2) (by positivity)
  have hJ : |rotate (basis j) i| ≤ 1 := by
    simpa only [plane_basis_norm] using rotated_coord_bound (basis j) i
  have hd : |2 * x j| ≤ 2 * ‖x‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left (plane_coord_bound x j) (by norm_num)
  have hs := radial_slope_bound t ht ‖x‖ hr (2 * x j) hd
  have hfirst : |radialFactor t (‖x‖ ^ 2) * rotate (basis j) i| ≤
      1 / (8 * Real.pi * t) := by
    rw [abs_mul]
    calc
      _ ≤ (1 / (8 * Real.pi * t)) * 1 :=
        mul_le_mul ha hJ (abs_nonneg _) (by positivity)
      _ = _ := mul_one _
  have hsecond : |radialSlope t (‖x‖ ^ 2) (2 * x j) * rotate x i| ≤
      4 / (8 * Real.pi * t) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (rotated_coord_bound x i)
      (abs_nonneg _)).trans hs
  calc
    _ ≤ |radialFactor t (‖x‖ ^ 2) * rotate (basis j) i| +
        |radialSlope t (‖x‖ ^ 2) (2 * x j) * rotate x i| :=
      abs_add_le _ _
    _ ≤ 1 / (8 * Real.pi * t) + 4 / (8 * Real.pi * t) :=
      add_le_add hfirst hsecond
    _ = 5 / (8 * Real.pi * t) := by ring

theorem oseen_derivative_bound (t : ℝ) (ht : 0 < t) (x : Plane) (hx : x ≠ 0)
    (i j : Fin 2) :
    |jac (oseen t) x (i,j)| ≤ 5 / (8 * Real.pi * t) := by
  change |(fderiv ℝ (oseen t) x (basis j)) i| ≤ _
  by_cases hd : DifferentiableAt ℝ (oseen t) x
  · have hf : HasFDerivAt (oseen t) (fderiv ℝ (oseen t) x)
        (x + (0 : ℝ) • basis j) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have hcomp : HasDerivAt (oseen t ∘ (fun s : ℝ => x + s • basis j))
        (fderiv ℝ (oseen t) x (basis j)) 0 :=
      hf.comp_hasDerivAt 0 (plane_line_deriv x (basis j))
    rw [Function.comp_def] at hcomp
    rw [hcomp.unique (oseen_line_deriv t x hx j)]
    exact oseen_line_component_bound t ht x hx i j
  · rw [fderiv_zero_of_not_differentiableAt hd]
    change |(0 : ℝ)| ≤ 5 / (8 * Real.pi * t)
    rw [abs_zero]
    positivity

/-- Classical curl of the positive-time vortex off the removable center. -/
theorem vortex_curl_pointwise {t : ℝ} (ht : 0 < t) {x : Plane} (hx : x ≠ 0) :
    jac (oseen t) x (1,0) - jac (oseen t) x (0,1) = gaussian t x := by
  have hJ (j : Fin 2) : fderiv ℝ (oseen t) x (basis j) =
      radialFactor t (‖x‖^2) • rotate (basis j) +
        radialSlope t (‖x‖^2) (2*x j) • rotate x := by
    have hf : HasFDerivAt (oseen t) (fderiv ℝ (oseen t) x)
        (x + (0:ℝ) • basis j) := by
      simpa only [zero_smul,add_zero] using
        ((smooth_oseen t ht).differentiable (by simp) x).hasFDerivAt
    have hcomp : HasDerivAt (oseen t ∘ (fun s : ℝ => x + s • basis j))
        (fderiv ℝ (oseen t) x (basis j)) 0 :=
      hf.comp_hasDerivAt 0 (plane_line_deriv x (basis j))
    rw [Function.comp_def] at hcomp
    exact hcomp.unique (oseen_line_deriv t x hx j)
  have hr := sq_pos_of_pos (norm_pos_iff.mpr hx)
  change fderiv ℝ (oseen t) x (basis 0) 1 - fderiv ℝ (oseen t) x (basis 1) 0 = _
  rw [hJ,hJ,radial_slope_identity t ht _ hr,radial_slope_identity t ht _ hr]
  change (radialFactor t (‖x‖^2) * basis 0 0 +
    (Real.exp (-‖x‖^2/(4*t))/(8*Real.pi*t)-radialFactor t (‖x‖^2))*(2*x 0)/‖x‖^2*x 0) -
    (radialFactor t (‖x‖^2) * (-(basis 1 1)) +
    (Real.exp (-‖x‖^2/(4*t))/(8*Real.pi*t)-radialFactor t (‖x‖^2))*(2*x 1)/‖x‖^2*(-x 1)) = _
  simp only [basis_coord,ite_true]
  generalize radialFactor t (‖x‖^2) = A
  unfold gaussian
  generalize Real.exp (-‖x‖^2/(4*t)) = E
  field_simp
  rw [plane_norm_sq]
  ring

end ExteriorFlow
