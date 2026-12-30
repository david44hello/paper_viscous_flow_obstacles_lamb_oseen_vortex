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

/-! # Solenoidal tests supported away from the origin -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private lemma point_fderiv_const {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Plane → E} {x : Plane} {c : E}
    (h : f =ᶠ[𝓝 x] fun _ => c) :
    fderiv ℝ f x = 0 := by
  rw [h.fderiv_eq]
  simp

private lemma point_perp_const {f : Plane → ℝ} {x : Plane} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) :
    perpTest f x = 0 := by
  have hd := point_fderiv_const h
  ext i
  fin_cases i
  · change -(fderiv ℝ f x (basis 1)) = 0
    rw [hd]
    simp
  · change fderiv ℝ f x (basis 0) = 0
    rw [hd]; rfl

private lemma point_smul_smooth (k : ℝ) :
    ContDiff ℝ ∞ (fun x : Plane => k • x) := by
  have hc : ContDiff ℝ ∞ (fun _ : Plane => k) := contDiff_const
  have hi : ContDiff ℝ ∞ (fun x : Plane => x) := contDiff_id
  have h := hc.smul hi
  exact h

private lemma point_inner_zero {η Φ : Plane → ℝ} (hη : innerBump η)
    {k : ℝ} (hk : 1 ≤ k) {x : Plane} (hx : 2 / k < ‖x‖) :
    innerCut η Φ k x = 0 := by
  have hk0 : 0 < k := lt_of_lt_of_le zero_lt_one hk
  have hlarge : 2 < ‖k • x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk0, mul_comm]
    exact (div_lt_iff₀ hk0).mp hx
  unfold innerCut
  rw [hη.2.2 _ hlarge.le, zero_mul]

private lemma point_inner_test {η Φ : Plane → ℝ}
    (hη : innerBump η) (hΦ : scalarTest univ Φ)
    {k : ℝ} (hk : 1 ≤ k) :
    scalarTest univ (innerCut η Φ k) := by
  refine ⟨?_, ?_, subset_univ _⟩
  · have hs := point_smul_smooth k
    have he : ContDiff ℝ ∞ (fun x : Plane => η (k • x)) :=
      hη.1.1.comp hs
    have hc : ContDiff ℝ ∞ (fun _ : Plane => Φ 0) := contDiff_const
    exact he.mul (hΦ.1.sub hc)
  · have hb := isCompact_closedBall (0 : Plane) (2 / k)
    change IsCompact (closure (Function.support (innerCut η Φ k)))
    refine hb.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hb.isClosed)
    intro x hx
    change innerCut η Φ k x ≠ 0 at hx
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_not_gt (fun h => hx (point_inner_zero hη hk h))

private lemma point_scalar_sub {f g : Plane → ℝ}
    (hf : scalarTest univ f) (hg : scalarTest univ g) :
    scalarTest univ (f - g) := by
  refine ⟨hf.1.sub hg.1, ?_, subset_univ _⟩
  have hK : IsCompact (tsupport f ∪ tsupport g) :=
    IsCompact.union hf.2.1 hg.2.1
  change IsCompact (closure (Function.support (f - g)))
  refine hK.of_isClosed_subset isClosed_closure
    (closure_minimal ?_ hK.isClosed)
  intro x hx
  change f x - g x ≠ 0 at hx
  by_cases h : f x = 0
  · right
    apply subset_closure
    change g x ≠ 0
    intro hg0
    exact hx (by rw [h, hg0, sub_self])
  · left
    exact subset_closure (show x ∈ Function.support f from h)

private lemma point_perp_sub {f g : Plane → ℝ}
    (hf : scalarTest univ f) (hg : scalarTest univ g) :
    perpTest (f - g) = perpTest f - perpTest g := by
  funext x
  have hdf : DifferentiableAt ℝ f x :=
    hf.1.differentiable (by simp) x
  have hdg : DifferentiableAt ℝ g x :=
    hg.1.differentiable (by simp) x
  have hd : fderiv ℝ (f - g) x = fderiv ℝ f x - fderiv ℝ g x :=
    (hdf.hasFDerivAt.sub hdg.hasFDerivAt).fderiv
  ext i
  fin_cases i
  · change -(fderiv ℝ (f - g) x (basis 1)) =
      -(fderiv ℝ f x (basis 1)) - -(fderiv ℝ g x (basis 1))
    rw [hd]
    change -(fderiv ℝ f x (basis 1) - fderiv ℝ g x (basis 1)) = _
    ring
  · change fderiv ℝ (f - g) x (basis 0) =
      fderiv ℝ f x (basis 0) - fderiv ℝ g x (basis 0)
    exact congrArg (fun A : Plane →L[ℝ] ℝ => A (basis 0)) hd

private lemma point_away_support {η Φ : Plane → ℝ} (hη : innerBump η)
    (k : ℝ) :
    tsupport (perpTest (Φ - innerCut η Φ k)) ⊆ away := by
  have hs : Continuous (fun x : Plane => k • x) :=
    (point_smul_smooth k).continuous
  have hc : Continuous (fun x : Plane => ‖k • x‖) := hs.norm
  have ho : IsOpen {x : Plane | ‖k • x‖ < 1} :=
    isOpen_lt hc continuous_const
  have hclosed : IsClosed {x : Plane | 1 ≤ ‖k • x‖} :=
    isClosed_le continuous_const hc
  have hsub : tsupport (perpTest (Φ - innerCut η Φ k)) ⊆
      {x : Plane | 1 ≤ ‖k • x‖} := by
    refine closure_minimal ?_ hclosed
    intro x hx
    change perpTest (Φ - innerCut η Φ k) x ≠ 0 at hx
    change 1 ≤ ‖k • x‖
    by_contra! hsmall
    apply hx
    apply point_perp_const (c := Φ 0)
    have hn : ∀ᶠ y in 𝓝 x, ‖k • y‖ < 1 :=
      ho.mem_nhds hsmall
    filter_upwards [hn] with y hy
    change Φ y - η (k • y) * (Φ y - Φ 0) = Φ 0
    rw [hη.2.1 _ hy.le, one_mul, sub_sub_cancel]
  intro x hx
  have hb : 1 ≤ ‖k • x‖ := hsub hx
  change x ∉ ({0} : Set Plane)
  intro hx0
  have hz : x = 0 := hx0
  rw [hz, smul_zero, norm_zero] at hb
  exact (not_le_of_gt (show (0 : ℝ) < 1 from zero_lt_one)) hb

private lemma point_outer_zero {η Φ : Plane → ℝ} (hη : innerBump η)
    {k : ℝ} (hk : 1 ≤ k) (x : Plane) (hx : 2 / k < ‖x‖) :
    pointError η Φ k x = 0 ∧ jac (pointError η Φ k) x = 0 := by
  have ho : IsOpen {y : Plane | 2 / k < ‖y‖} :=
    isOpen_lt continuous_const continuous_norm
  have hz : ∀ y : Plane, 2 / k < ‖y‖ → pointError η Φ k y = 0 := by
    intro y hy
    change perpTest (innerCut η Φ k) y = 0
    apply point_perp_const (c := 0)
    have hn : ∀ᶠ z in 𝓝 y, 2 / k < ‖z‖ :=
      ho.mem_nhds hy
    filter_upwards [hn] with z hlarge
    exact point_inner_zero hη hk hlarge
  refine ⟨hz x hx, ?_⟩
  have he : pointError η Φ k =ᶠ[𝓝 x] fun _ => (0 : Plane) := by
    have hn : ∀ᶠ y in 𝓝 x, 2 / k < ‖y‖ :=
      ho.mem_nhds hx
    filter_upwards [hn] with y hy
    exact hz y hy
  have hd := point_fderiv_const he
  unfold jac
  rw [hd]; rfl

theorem point_support {η Φ : Plane → ℝ} (hη : innerBump η) (hΦ : scalarTest univ Φ)
    {k : ℝ} (hk : 1 ≤ k) :
    test away (perpTest Φ - pointError η Φ k) ∧ test univ (pointError η Φ k) ∧
    ∀ x, 2 / k < ‖x‖ → pointError η Φ k x = 0 ∧ jac (pointError η Φ k) x = 0 := by
  have hi := point_inner_test hη hΦ hk
  have hd := test_perp (point_scalar_sub hΦ hi)
  have heq : perpTest (Φ - innerCut η Φ k) =
      perpTest Φ - pointError η Φ k :=
    point_perp_sub hΦ hi
  refine ⟨?_, test_perp hi, ?_⟩
  · rw [← heq]
    exact ⟨hd.1, hd.2.1, point_away_support hη k, hd.2.2.2⟩
  · intro x hx
    exact point_outer_zero hη hk x hx

end ExteriorFlow
