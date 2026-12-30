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
public import ExteriorFlow.CurlTrace
public import ExteriorFlow.PerpSolenoidal
public import ExteriorFlow.PerpAdmissible
public import ExteriorFlow.PointCut

/-! # Scale independent bounds for a localized stream test -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private def psPerp : (Plane →L[ℝ] ℝ) →L[ℝ] Plane :=
  let L : (Plane →L[ℝ] ℝ) →ₗ[ℝ] Plane :=
    { toFun := fun A => !₂[-A (basis 1), A (basis 0)]
      map_add' := by
        intro A B
        ext i
        fin_cases i
        · change -(A (basis 1) + B (basis 1)) =
            -A (basis 1) + -B (basis 1)
          ring
        · rfl
      map_smul' := by
        intro c A
        ext i
        fin_cases i
        · change -(c * A (basis 1)) = c * (-A (basis 1))
          ring
        · rfl }
  L.toContinuousLinearMap

private def psJac : (Plane →L[ℝ] Plane) →L[ℝ] Matrix2 :=
  let L : (Plane →L[ℝ] Plane) →ₗ[ℝ] Matrix2 :=
    { toFun := fun A => WithLp.toLp 2 (fun ij => A (basis ij.2) ij.1)
      map_add' := by
        intro A B
        rfl
      map_smul' := by
        intro a A
        rfl }
  L.toContinuousLinearMap

private def psProfile (η Φ : Plane → ℝ) (p : Plane × Plane × ℝ) : Plane :=
  psPerp (η p.2.1 • fderiv ℝ Φ p.1 + p.2.2 • fderiv ℝ η p.2.1)

private def psArgs (Φ : Plane → ℝ) (k : ℝ) (x : Plane) :
    Plane × Plane × ℝ :=
  (x, k • x, k * (Φ x - Φ 0))

private lemma psProfile_smooth {η Φ : Plane → ℝ}
    (hη : ContDiff ℝ ∞ η) (hΦ : ContDiff ℝ ∞ Φ) :
    ContDiff ℝ ∞ (psProfile η Φ) := by
  have hDη : ContDiff ℝ ∞ (fderiv ℝ η) :=
    hη.fderiv_right (by simp)
  have hDΦ : ContDiff ℝ ∞ (fderiv ℝ Φ) :=
    hΦ.fderiv_right (by simp)
  have h1 : ContDiff ℝ ∞ (fun p : Plane × Plane × ℝ => p.1) :=
    contDiff_fst
  have h23 : ContDiff ℝ ∞ (fun p : Plane × Plane × ℝ => p.2) :=
    contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun p : Plane × Plane × ℝ => p.2.1) :=
    h23.fst
  have h3 : ContDiff ℝ ∞ (fun p : Plane × Plane × ℝ => p.2.2) :=
    h23.snd
  exact psPerp.contDiff.comp
    (((hη.comp h2).smul (hDΦ.comp h1)).add
      (h3.smul (hDη.comp h2)))

private lemma ps_factor {η Φ : Plane → ℝ}
    (hη : Differentiable ℝ η) (hΦ : Differentiable ℝ Φ) (k : ℝ) :
    pointError η Φ k = psProfile η Φ ∘ psArgs Φ k := by
  funext x
  let L : Plane →L[ℝ] Plane := k • ContinuousLinearMap.id ℝ Plane
  have hL : HasFDerivAt (fun y : Plane => k • y) L x :=
    L.hasFDerivAt
  have he : HasFDerivAt (fun y : Plane => η (k • y))
      ((fderiv ℝ η (k • x)).comp L) x :=
    (hη (k • x)).hasFDerivAt.comp x hL
  have hp : HasFDerivAt (fun y : Plane => Φ y - Φ 0)
      (fderiv ℝ Φ x) x :=
    (hΦ x).hasFDerivAt.sub_const (Φ 0)
  have hD : fderiv ℝ (innerCut η Φ k) x =
      η (k • x) • fderiv ℝ Φ x +
        (k * (Φ x - Φ 0)) • fderiv ℝ η (k • x) := by
    refine (he.smul hp).fderiv.trans ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [L, smul_eq_mul]; ring
  change psPerp (fderiv ℝ (innerCut η Φ k) x) =
    psPerp (η (k • x) • fderiv ℝ Φ x +
      (k * (Φ x - Φ 0)) • fderiv ℝ η (k • x))
  exact congrArg psPerp hD

private lemma ps_mean_bound {Φ : Plane → ℝ} (hΦ : Differentiable ℝ Φ)
    {M : ℝ}
    (hM : ∀ y ∈ Metric.closedBall (0 : Plane) 2, ‖fderiv ℝ Φ y‖ ≤ M)
    {x : Plane} (hx : x ∈ Metric.closedBall (0 : Plane) 2) :
    ‖Φ x - Φ 0‖ ≤ M * ‖x‖ := by
  have hz : (0 : Plane) ∈ Metric.closedBall (0 : Plane) 2 := by
    simp
  have hd : ∀ y ∈ Metric.closedBall (0 : Plane) 2,
      HasFDerivWithinAt Φ (fderiv ℝ Φ y)
        (Metric.closedBall (0 : Plane) 2) y := by
    intro y _
    exact (hΦ y).hasFDerivAt.hasFDerivWithinAt
  simpa only [sub_zero] using
    (convex_closedBall (0 : Plane) (2 : ℝ)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      hd hM hz hx

private lemma psArgs_mem {Φ : Plane → ℝ} (hΦ : Differentiable ℝ Φ)
    {M k : ℝ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    (hb : ∀ y ∈ Metric.closedBall (0 : Plane) 2, ‖fderiv ℝ Φ y‖ ≤ M)
    {x : Plane} (hx : ‖x‖ ≤ 2/k) :
    x ∈ Metric.closedBall (0 : Plane) 2 ∧
      psArgs Φ k x ∈ Metric.closedBall (0 : Plane × Plane × ℝ) (2*M) := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hkx : k * ‖x‖ ≤ 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hk0).mp hx
  have hx2 : ‖x‖ ≤ 2 :=
    (le_mul_of_one_le_left (norm_nonneg x) hk).trans hkx
  have hxB : x ∈ Metric.closedBall (0 : Plane) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hx2
  have hsub := ps_mean_bound hΦ hb hxB
  have h2M : 2 ≤ 2 * M :=
    le_mul_of_one_le_right (by norm_num) hM
  refine ⟨hxB, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change max ‖x‖ (max ‖k • x‖ ‖k * (Φ x - Φ 0)‖) ≤ 2 * M
  refine max_le (hx2.trans h2M) (max_le ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk0]
    exact hkx.trans h2M
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos hk0]
    calc
      k * ‖Φ x - Φ 0‖ ≤ k * (M * ‖x‖) :=
        mul_le_mul_of_nonneg_left hsub hk0.le
      _ = (k * ‖x‖) * M := by ring
      _ ≤ 2 * M := mul_le_mul_of_nonneg_right hkx hM0

private lemma psArgs_deriv {Φ : Plane → ℝ} (hΦ : Differentiable ℝ Φ)
    {M k : ℝ} (hM : 1 ≤ M) (hk : 1 ≤ k)
    {x : Plane} (hx : ‖fderiv ℝ Φ x‖ ≤ M) :
    DifferentiableAt ℝ (psArgs Φ k) x ∧
      ‖fderiv ℝ (psArgs Φ k) x‖ ≤ M * k := by
  let I : Plane →L[ℝ] Plane := ContinuousLinearMap.id ℝ Plane
  have hid : HasFDerivAt (fun y : Plane => y) I x :=
    I.hasFDerivAt
  have hp : HasFDerivAt (fun y : Plane => Φ y - Φ 0)
      (fderiv ℝ Φ x) x :=
    (hΦ x).hasFDerivAt.sub_const (Φ 0)
  have hd : HasFDerivAt (psArgs Φ k)
      (I.prod ((k • I).prod (k • fderiv ℝ Φ x))) x :=
    hid.prodMk ((hid.const_smul k).prodMk (hp.const_smul k))
  have hk0 : 0 ≤ k := le_trans zero_le_one hk
  have hM0 : 0 ≤ M := le_trans zero_le_one hM
  have hkm : k ≤ M * k := le_mul_of_one_le_left hk0 hM
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM0 hk0) ?_
  intro v
  change max ‖v‖ (max ‖k • v‖ ‖k • fderiv ℝ Φ x v‖) ≤ M * k * ‖v‖
  refine max_le ?_ (max_le ?_ ?_)
  · exact le_mul_of_one_le_left (norm_nonneg v) (hk.trans hkm)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_right hkm (norm_nonneg v)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hk0]
    calc
      k * ‖fderiv ℝ Φ x v‖ ≤ k * (M * ‖v‖) := by
        apply mul_le_mul_of_nonneg_left _ hk0
        exact ((fderiv ℝ Φ x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right hx (norm_nonneg v))
      _ = M * k * ‖v‖ := by ring

private lemma ps_jac_comp {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Plane} {g : Plane → E} {x : Plane}
    (hF : DifferentiableAt ℝ F (g x)) (hg : DifferentiableAt ℝ g x)
    {A B : ℝ} (hA : ‖fderiv ℝ F (g x)‖ ≤ A)
    (hB : ‖fderiv ℝ g x‖ ≤ B) :
    ‖jac (F ∘ g) x‖ ≤ ‖psJac‖ * (A * B) := by
  change ‖psJac (fderiv ℝ (F ∘ g) x)‖ ≤ ‖psJac‖ * (A * B)
  rw [(hF.hasFDerivAt.comp x hg.hasFDerivAt).fderiv]
  refine (psJac.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact ((fderiv ℝ F (g x)).opNorm_comp_le (fderiv ℝ g x)).trans
    (mul_le_mul hA hB (norm_nonneg _) ((norm_nonneg _).trans hA))

theorem point_size {η Φ : Plane → ℝ} (hη : innerBump η) (hΦ : scalarTest univ Φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℝ, 1 ≤ k → ∀ x, ‖x‖ ≤ 2/k →
      ‖pointError η Φ k x‖ ≤ C ∧ ‖jac (pointError η Φ k) x‖ ≤ C*k := by
  have hdη : Differentiable ℝ η := hη.1.1.differentiable (by simp)
  have hdΦ : Differentiable ℝ Φ := hΦ.1.differentiable (by simp)
  have hcΦ : Continuous (fderiv ℝ Φ) :=
    hΦ.1.continuous_fderiv (by simp)
  obtain ⟨D, hD⟩ :=
    (isCompact_closedBall (0 : Plane) (2 : ℝ)).exists_bound_of_continuousOn
      hcΦ.continuousOn
  let M : ℝ := max 1 D
  have hM : 1 ≤ M := le_max_left _ _
  have hb : ∀ y ∈ Metric.closedBall (0 : Plane) 2,
      ‖fderiv ℝ Φ y‖ ≤ M := by
    intro y hy
    exact (hD y hy).trans (le_max_right _ _)
  have hU := psProfile_smooth hη.1.1 hΦ.1
  have hcU : Continuous (fderiv ℝ (psProfile η Φ)) :=
    hU.continuous_fderiv (by simp)
  have hK := isCompact_closedBall (0 : Plane × Plane × ℝ) (2 * M)
  obtain ⟨A, hA⟩ :=
    hK.exists_bound_of_continuousOn hU.continuous.continuousOn
  obtain ⟨B, hB⟩ :=
    hK.exists_bound_of_continuousOn hcU.continuousOn
  let C : ℝ := max 1 (max A (‖psJac‖ * B * M))
  have hC : 0 < C :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hAC : A ≤ C :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hBC : ‖psJac‖ * B * M ≤ C :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro k hk x hx
  obtain ⟨hxB, hxK⟩ := psArgs_mem hdΦ hM hk hb hx
  obtain ⟨hdg, hbg⟩ := psArgs_deriv hdΦ hM hk (hb x hxB)
  rw [ps_factor hdη hdΦ k]
  constructor
  · exact (hA _ hxK).trans hAC
  · calc
      ‖jac (psProfile η Φ ∘ psArgs Φ k) x‖
          ≤ ‖psJac‖ * (B * (M * k)) :=
        ps_jac_comp (hU.differentiable (by simp) (psArgs Φ k x))
          hdg (hB _ hxK) hbg
      _ = (‖psJac‖ * B * M) * k := by ring
      _ ≤ C * k :=
        mul_le_mul_of_nonneg_right hBC (le_trans zero_le_one hk)

end ExteriorFlow
