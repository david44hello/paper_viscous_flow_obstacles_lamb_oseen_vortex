-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.SmoothVortex
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.VortexBound
public import ExteriorFlow.CutoffPoint
public import ExteriorFlow.CompactJac

/-! # Square integrability of the fundamental vortex gradient -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private lemma og_plane_sq (x : Plane) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs]

private lemma og_coord (x : Plane) (i : Fin 2) :
    ‖x i‖ ≤ ‖x‖ := by
  have h : ‖x i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  calc
    ‖x i‖ = Real.sqrt (‖x i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖x‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖x‖ := Real.sqrt_sq (norm_nonneg _)

private lemma og_basis_norm (j : Fin 2) : ‖basis j‖ = 1 := by
  have h : ‖basis j‖ ^ 2 = 1 := by
    rw [og_plane_sq]
    fin_cases j <;> simp [basis]
  rw [← Real.sqrt_sq (norm_nonneg (basis j)), h, Real.sqrt_one]

private lemma og_rotate_norm (x : Plane) : ‖rotate x‖ = ‖x‖ := by
  have h : ‖rotate x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [og_plane_sq, og_plane_sq x]
    simp [rotate, add_comm]
  rw [← Real.sqrt_sq (norm_nonneg (rotate x)), h, Real.sqrt_sq (norm_nonneg x)]

private lemma og_rotate_line (x v : Plane) (s : ℝ) :
    rotate (x + s • v) = rotate x + s • rotate v := by
  ext i
  fin_cases i <;> simp [rotate]; ring

private lemma og_line_deriv (x v : Plane) :
    HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
  have h :=
    (hasDerivAt_const (0 : ℝ) x).add ((hasDerivAt_id' (0 : ℝ)).smul_const v)
  simp only [zero_add, one_smul] at h
  exact h

private lemma og_sq_deriv (x : Plane) (j : Fin 2) :
    HasDerivAt (fun s : ℝ => ‖x + s • basis j‖ ^ 2) (2 * x j) 0 := by
  have heq : (fun s : ℝ => ‖x + s • basis j‖ ^ 2) =
      fun s : ℝ => ‖x‖ ^ 2 + 2 * x j * s + s * s := by
    funext s
    rw [og_plane_sq, og_plane_sq x]
    fin_cases j <;> simp [basis] <;> ring
  rw [heq]
  have hi := hasDerivAt_id' (0 : ℝ)
  have h :=
    ((hasDerivAt_const (0 : ℝ) (‖x‖ ^ 2)).add
      (hi.const_mul (2 * x j))).add (hi.mul hi)
  simp only [zero_add, add_zero, mul_one, mul_zero] at h
  exact h

private lemma og_scaled (t : ℝ) (x : Plane) :
    (2 * Real.pi * ‖x‖ ^ 2) • oseen t x =
      (1 - Real.exp (-‖x‖ ^ 2 / (4 * t))) • rotate x := by
  by_cases hx : x = 0
  · subst x
    simp [oseen]
  · have hr := norm_pos_iff.mpr hx
    have hn : 2 * Real.pi * ‖x‖ ^ 2 ≠ 0 := by positivity
    unfold oseen
    rw [smul_smul, mul_comm, div_mul_cancel₀ _ hn]

private lemma og_deriv_identity (t : ℝ) (ht : 0 < t)
    (x : Plane) (j : Fin 2) :
    (2 * Real.pi * ‖x‖ ^ 2) • (fderiv ℝ (oseen t) x (basis j)) +
      (2 * Real.pi * (2 * x j)) • oseen t x =
    (1 - Real.exp (-‖x‖ ^ 2 / (4 * t))) • rotate (basis j) +
      (-(Real.exp (-‖x‖ ^ 2 / (4 * t)) * (-(2 * x j) / (4 * t)))) •
        rotate x := by
  let z : ℝ → Plane := fun s => x + s • basis j
  have hz : z 0 = x := by simp [z]
  have hline : HasDerivAt z (basis j) 0 := og_line_deriv x (basis j)
  have hq : HasDerivAt (fun s => ‖z s‖ ^ 2) (2 * x j) 0 :=
    og_sq_deriv x j
  have hu : HasDerivAt (fun s => oseen t (z s))
      (fderiv ℝ (oseen t) x (basis j)) 0 := by
    have hd : DifferentiableAt ℝ (oseen t) (z 0) :=
      (smooth_oseen t ht).differentiable (by simp) (z 0)
    have h := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    rw [hz] at h
    exact h
  have hr : HasDerivAt (fun s => rotate (z s)) (rotate (basis j)) 0 := by
    change HasDerivAt (fun s : ℝ => rotate (x + s • basis j))
      (rotate (basis j)) 0
    simp_rw [og_rotate_line]
    exact og_line_deriv (rotate x) (rotate (basis j))
  have hleft : HasDerivAt
      (fun s => (1 - Real.exp (-‖z s‖ ^ 2 / (4 * t))) • rotate (z s))
      ((2 * Real.pi * ‖x‖ ^ 2) • (fderiv ℝ (oseen t) x (basis j)) +
        (2 * Real.pi * (2 * x j)) • oseen t x) 0 := by
    simp_rw [← og_scaled t]
    have h := (hq.const_mul (2 * Real.pi)).smul hu
    simp only [hz] at h
    exact h
  have hright : HasDerivAt
      (fun s => (1 - Real.exp (-‖z s‖ ^ 2 / (4 * t))) • rotate (z s))
      ((1 - Real.exp (-‖x‖ ^ 2 / (4 * t))) • rotate (basis j) +
        (-(Real.exp (-‖x‖ ^ 2 / (4 * t)) * (-(2 * x j) / (4 * t)))) •
          rotate x) 0 := by
    have hneg : HasDerivAt (fun s => -‖z s‖ ^ 2) (-(2 * x j)) 0 :=
      hq.neg
    have h := (((hneg.div_const (4 * t)).exp).const_sub (1 : ℝ)).smul hr
    simp only [hz] at h
    exact h
  exact hleft.unique hright

private lemma og_exp_estimate (q : ℝ) :
    q * Real.exp (-q) ≤ 1 := by
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos q), one_mul]
  linarith [Real.add_one_le_exp q]

private lemma og_deriv_decay (t : ℝ) (ht : 0 < t)
    (x : Plane) (hx : 0 < ‖x‖) (j : Fin 2) :
    ‖x‖ ^ 2 * ‖fderiv ℝ (oseen t) x (basis j)‖ ≤ 5 := by
  let q : ℝ := ‖x‖ ^ 2 / (4 * t)
  let E : ℝ := Real.exp (-‖x‖ ^ 2 / (4 * t))
  have h4t : 0 < 4 * t := by positivity
  have hq : 0 ≤ q := by
    unfold q
    positivity
  have heq : E = Real.exp (-q) := by
    unfold E q
    rw [neg_div]
  have hE : 0 < E := Real.exp_pos _
  have hE1 : E ≤ 1 := by
    rw [heq, Real.exp_le_one_iff]
    exact neg_nonpos.mpr hq
  have hsmall : |1 - E| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr hE1)]
    exact sub_le_self _ hE.le
  have hqE : q * E ≤ 1 := by
    rw [heq]
    exact og_exp_estimate q
  have hd : |2 * x j| ≤ 2 * ‖x‖ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [Real.norm_eq_abs] using og_coord x j) (by norm_num)
  have hscale : 0 < 2 * Real.pi * ‖x‖ ^ 2 := by positivity
  have hu : 2 * Real.pi * ‖x‖ ^ 2 * ‖oseen t x‖ ≤ ‖x‖ := by
    calc
      _ = ‖(2 * Real.pi * ‖x‖ ^ 2) • oseen t x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale]
      _ = |1 - E| * ‖x‖ := by
        rw [og_scaled, norm_smul, Real.norm_eq_abs, og_rotate_norm]
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hsmall hx.le
      _ = ‖x‖ := one_mul _
  have hu' : 2 * Real.pi * ‖x‖ * ‖oseen t x‖ ≤ 1 := by
    apply le_of_mul_le_mul_right _ hx
    calc
      _ = 2 * Real.pi * ‖x‖ ^ 2 * ‖oseen t x‖ := by ring
      _ ≤ ‖x‖ := hu
      _ = 1 * ‖x‖ := (one_mul _).symm
  have hA : ‖(1 - E) • rotate (basis j)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, og_rotate_norm, og_basis_norm, mul_one]
    exact hsmall
  have hB : ‖(-(E * (-(2 * x j) / (4 * t)))) • rotate x‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, og_rotate_norm, abs_neg, abs_mul,
      abs_of_pos hE, abs_div, abs_neg, abs_of_pos h4t]
    calc
      _ ≤ E * (2 * ‖x‖ / (4 * t)) * ‖x‖ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hd h4t.le) hE.le) hx.le
      _ = 2 * (q * E) := by
        unfold q
        ring
      _ ≤ 2 := by linarith only [hqE]
  have hC : ‖(2 * Real.pi * (2 * x j)) • oseen t x‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (show 0 < 2 * Real.pi by positivity)]
    calc
      _ ≤ 2 * Real.pi * (2 * ‖x‖) * ‖oseen t x‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hd (by positivity)) (norm_nonneg _)
      _ = 2 * (2 * Real.pi * ‖x‖ * ‖oseen t x‖) := by ring
      _ ≤ 2 := by linarith only [hu']
  have hb : ‖(2 * Real.pi * ‖x‖ ^ 2) •
      (fderiv ℝ (oseen t) x (basis j))‖ ≤ 5 := by
    rw [eq_sub_iff_add_eq.mpr (og_deriv_identity t ht x j)]
    refine (norm_sub_le _ _).trans ?_
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add hA hB)) hC).trans
      (by norm_num)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hscale] at hb
  calc
    _ ≤ (2 * Real.pi) * (‖x‖ ^ 2 * ‖fderiv ℝ (oseen t) x (basis j)‖) := by
      exact le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three])
    _ ≤ 5 := by
      rw [← mul_assoc]
      exact hb

private lemma og_tail (t : ℝ) (ht : 0 < t)
    (x : Plane) (hx : 1 ≤ ‖x‖) :
    (1 + ‖x‖) ^ 4 * ‖jac (oseen t) x‖ ^ 2 ≤ 1600 := by
  have hr : 0 < ‖x‖ := by linarith
  have hweight : (1 + ‖x‖) ^ 2 ≤ 4 * ‖x‖ ^ 2 := by
    calc
      _ ≤ (2 * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      _ = 4 * ‖x‖ ^ 2 := by ring
  have hentry : ∀ ij : Fin 2 × Fin 2,
      (1 + ‖x‖) ^ 4 * ‖jac (oseen t) x ij‖ ^ 2 ≤ 400 := by
    rintro ⟨i, j⟩
    let a : ℝ := ‖jac (oseen t) x (i, j)‖
    have ha : 0 ≤ a := norm_nonneg _
    have hb : ‖x‖ ^ 2 * a ≤ 5 := by
      have hc : a ≤ ‖fderiv ℝ (oseen t) x (basis j)‖ :=
        og_coord (fderiv ℝ (oseen t) x (basis j)) i
      exact (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
        (og_deriv_decay t ht x hr j)
    have hh : (1 + ‖x‖) ^ 2 * a ≤ 20 := by
      calc
        _ ≤ 4 * ‖x‖ ^ 2 * a := mul_le_mul_of_nonneg_right hweight ha
        _ = 4 * (‖x‖ ^ 2 * a) := mul_assoc _ _ _
        _ ≤ 20 := by linarith only [hb]
    change (1 + ‖x‖) ^ 4 * a ^ 2 ≤ 400
    calc
      _ = ((1 + ‖x‖) ^ 2 * a) ^ 2 := by ring
      _ ≤ (20 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hh 2
      _ = 400 := by norm_num
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  calc
    _ ≤ ∑ _ij : Fin 2 × Fin 2, (400 : ℝ) :=
      Finset.sum_le_sum fun ij _ => hentry ij
    _ = 1600 := by norm_num [Finset.sum_const, Fintype.card_prod]

private def ogJacLinear : (Plane →L[ℝ] Plane) →ₗ[ℝ] Matrix2 where
  toFun A := WithLp.toLp 2 (fun ij => A (basis ij.2) ij.1)
  map_add' := by
    intro A B
    rfl
  map_smul' := by
    intro a A
    rfl

private lemma og_continuous_jac (t : ℝ) (ht : 0 < t) :
    Continuous (jac (oseen t)) := by
  have hd : Continuous (fderiv ℝ (oseen t)) :=
    (smooth_oseen t ht).continuous_fderiv (by simp)
  exact ogJacLinear.toContinuousLinearMap.continuous.comp hd

private lemma og_global_bound (t : ℝ) (ht : 0 < t) :
    ∃ C : ℝ, ∀ x : Plane,
      (1 + ‖x‖) ^ 4 * ‖jac (oseen t) x‖ ^ 2 ≤ C := by
  have hc := og_continuous_jac t ht
  have hw : Continuous (fun x : Plane =>
      (1 + ‖x‖) ^ 4 * ‖jac (oseen t) x‖ ^ 2) := by
    fun_prop
  obtain ⟨C, hC⟩ :=
    ((isCompact_closedBall (0 : Plane) 1).image hw).bddAbove
  refine ⟨max C 1600, ?_⟩
  intro x
  rcases le_total 1 ‖x‖ with hx | hx
  · exact (og_tail t ht x hx).trans (le_max_right _ _)
  · refine le_trans ?_ (le_max_left _ _)
    exact hC ⟨x, by simpa [Metric.mem_closedBall] using hx, rfl⟩

private lemma og_integrable_weight :
    Integrable (fun x : Plane => (1 + ‖x‖) ^ (-(4 : ℝ))) volume := by
  apply integrable_one_add_norm
  norm_num [Plane, finrank_euclideanSpace]

theorem oseen_gradient {t : ℝ} (ht : 0 < t) : MemLp (jac (oseen t)) 2 volume := by
  have hc := og_continuous_jac t ht
  obtain ⟨C, hC⟩ := og_global_bound t ht
  have hs : Continuous (fun x : Plane => ‖jac (oseen t) x‖ ^ 2) := by
    fun_prop
  refine (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2 ?_
  refine (og_integrable_weight.const_mul C).mono' hs.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun x => ?_
  change ‖‖jac (oseen t) x‖ ^ 2‖ ≤ C * (1 + ‖x‖) ^ (-(4 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    Real.rpow_neg (by positivity),
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hC x

end ExteriorFlow
