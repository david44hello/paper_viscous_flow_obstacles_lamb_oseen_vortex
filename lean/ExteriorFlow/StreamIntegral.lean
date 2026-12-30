-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.NoSlip
public import ExteriorFlow.CurlTrace

/-! # Smooth scalar primitive of a planar divergence-free test -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ContDiff

private def streamCoord (i : Fin 2) : Plane →L[ℝ] ℝ :=
  ({ toFun := fun x : Plane => x i
     map_add' := by intro x y; rfl
     map_smul' := by intro r x; rfl } : Plane →ₗ[ℝ] ℝ).toContinuousLinearMap

private def streamForm : Plane →L[ℝ] Plane →L[ℝ] ℝ :=
  (streamCoord 1).smulRight (streamCoord 0) -
    (streamCoord 0).smulRight (streamCoord 1)

private theorem streamForm_apply (x y : Plane) :
    streamForm x y = x 1 * y 0 - x 0 * y 1 := by
  rfl

private theorem stream_expand (D : Plane →L[ℝ] Plane) (u : Plane) (i : Fin 2) :
    D u i = u 0 * D (basis 0) i + u 1 * D (basis 1) i := by
  have he : u = u 0 • basis 0 + u 1 • basis 1 := by
    ext j
    fin_cases j <;> simp [basis]
  calc
    D u i = D (u 0 • basis 0 + u 1 • basis 1) i :=
      congrArg (fun z : Plane => D z i) he
    _ = _ := by
      rw [map_add, map_smul, map_smul]; rfl

private theorem stream_symmetric {ψ : Field} (hp : test univ ψ)
    (x u v : Plane) :
    fderiv ℝ (fun y => streamForm (ψ y)) x u v =
      fderiv ℝ (fun y => streamForm (ψ y)) x v u := by
  have hd : HasFDerivAt (fun y => streamForm (ψ y))
      (streamForm.comp (fderiv ℝ ψ x)) x :=
    streamForm.hasFDerivAt.comp x
      ((hp.1.differentiable (by simp)) x).hasFDerivAt
  let D := fderiv ℝ ψ x
  have htr : D (basis 0) 0 + D (basis 1) 1 = 0 := by
    have h := hp.2.2.2 x
    rw [Fin.sum_univ_two] at h
    exact h
  rw [hd.fderiv]
  change streamForm (D u) v = streamForm (D v) u
  rw [streamForm_apply, streamForm_apply,
    stream_expand D u 1, stream_expand D u 0,
    stream_expand D v 1, stream_expand D v 0]
  linear_combination (u 1 * v 0 - u 0 * v 1) * htr

private theorem stream_integral_fderiv
    (F : Plane → ℝ → ℝ) (G : Plane → ℝ → Plane →L[ℝ] ℝ)
    (hF : ∀ x, Continuous (F x))
    (hG : Continuous (fun p : Plane × ℝ => G p.1 p.2))
    (hD : ∀ x t, HasFDerivAt (fun y => F y t) (G x t) x)
    (x : Plane) :
    HasFDerivAt (fun y => ∫ t in (0 : ℝ)..1, F y t)
      (∫ t in (0 : ℝ)..1, G x t) x := by
  let μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hbox : IsCompact (Metric.closedBall x 1 ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x 1).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hbox.exists_bound_of_continuousOn hG.continuousOn
  have hFm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) μ :=
    Eventually.of_forall fun y => (hF y).aestronglyMeasurable
  have hFi : Integrable (F x) μ :=
    ((hF x).intervalIntegrable 0 1).1
  have hGc : Continuous (G x) := by
    have hc : Continuous (fun t : ℝ => (x, t)) :=
      continuous_const.prodMk continuous_id
    exact hG.comp hc
  have hGm : AEStronglyMeasurable (G x) μ :=
    hGc.aestronglyMeasurable
  have hbound : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x 1, ‖G y t‖ ≤ C := by
    have hm : ∀ᵐ t ∂μ, t ∈ Ioc (0 : ℝ) 1 :=
      ae_restrict_mem measurableSet_Ioc
    filter_upwards [hm] with t ht
    intro y hy
    exact hC (y, t) ⟨Metric.ball_subset_closedBall hy, ht.1.le, ht.2⟩
  have hCi : Integrable (fun _ : ℝ => C) μ :=
    ((show Continuous (fun _ : ℝ => C) from continuous_const).intervalIntegrable 0 1).1
  have hdiff : ∀ᵐ t ∂μ, ∀ y ∈ Metric.ball x 1,
      HasFDerivAt (fun z => F z t) (G y t) y :=
    Eventually.of_forall fun t y _ => hD y t
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := F) (F' := G) (bound := fun _ : ℝ => C)
    (Metric.ball_mem_nhds x zero_lt_one) hFm hFi hGm hbound hCi hdiff

private theorem stream_radial_space
    (A : Plane → Plane →L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x u v, fderiv ℝ A x u v = fderiv ℝ A x v u)
    (x : Plane) (t : ℝ) :
    HasFDerivAt (fun y : Plane => A (t • y) y)
      (A (t • x) + t • (fderiv ℝ A (t • x) x)) x := by
  have hscale : HasFDerivAt (fun y : Plane => t • y)
      (t • ContinuousLinearMap.id ℝ Plane) x :=
    (t • ContinuousLinearMap.id ℝ Plane).hasFDerivAt
  have hid : HasFDerivAt (fun y : Plane => y)
      (ContinuousLinearMap.id ℝ Plane) x :=
    (ContinuousLinearMap.id ℝ Plane).hasFDerivAt
  have hc : HasFDerivAt (fun y : Plane => A (t • y))
      ((fderiv ℝ A (t • x)).comp (t • ContinuousLinearMap.id ℝ Plane)) x :=
    ((hA.differentiable (by simp)) (t • x)).hasFDerivAt.comp x hscale
  convert hc.clm_apply hid using 1
  ext y
  simp [hs (t • x) x y]

private theorem stream_radial_time
    (A : Plane → Plane →L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A)
    (x : Plane) (t : ℝ) :
    HasDerivAt (fun s : ℝ => s • A (s • x))
      (A (t • x) + t • (fderiv ℝ A (t • x) x)) t := by
  have hscale : HasDerivAt (fun s : ℝ => s • x) x t := by
    simpa using (hasDerivAt_id' t).smul_const x
  have hc : HasDerivAt (fun s : ℝ => A (s • x))
      (fderiv ℝ A (t • x) x) t :=
    ((hA.differentiable (by simp)) (t • x)).hasFDerivAt.comp_hasDerivAt t hscale
  have hm := (hasDerivAt_id' t).smul hc
  simp [add_comm] at hm
  exact hm

private theorem stream_radial_primitive
    (A : Plane → Plane →L[ℝ] ℝ) (hA : ContDiff ℝ ∞ A)
    (hs : ∀ x u v, fderiv ℝ A x u v = fderiv ℝ A x v u) :
    ∃ Φ : Plane → ℝ, ∀ x, HasFDerivAt Φ (A x) x := by
  let F : Plane → ℝ → ℝ := fun x t => A (t • x) x
  let G : Plane → ℝ → Plane →L[ℝ] ℝ :=
    fun x t => A (t • x) + t • (fderiv ℝ A (t • x) x)
  have hF : ∀ x, Continuous (F x) := by
    intro x
    have hc : Continuous (fun t : ℝ => t • x) :=
      continuous_id.smul continuous_const
    exact (hA.continuous.comp hc).clm_apply
      (show Continuous (fun _ : ℝ => x) from continuous_const)
  have hG : Continuous (fun p : Plane × ℝ => G p.1 p.2) := by
    have hc : Continuous (fun p : Plane × ℝ => p.2 • p.1) :=
      continuous_snd.smul continuous_fst
    have hd : Continuous (fderiv ℝ A) :=
      hA.continuous_fderiv (by simp)
    exact (hA.continuous.comp hc).add
      (continuous_snd.smul ((hd.comp hc).clm_apply continuous_fst))
  have hD : ∀ x t, HasFDerivAt (fun y => F y t) (G x t) x :=
    fun x t => stream_radial_space A hA hs x t
  refine ⟨fun y => ∫ t in (0 : ℝ)..1, F y t, ?_⟩
  intro x
  have hGc : Continuous (G x) := by
    have hc : Continuous (fun t : ℝ => (x, t)) :=
      continuous_const.prodMk continuous_id
    exact hG.comp hc
  have hi : (∫ t in (0 : ℝ)..1, G x t) = A x := by
    have ht : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => s • A (s • x)) (G x t) t :=
      fun t _ => stream_radial_time A hA x t
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt ht
      (hGc.intervalIntegrable 0 1)
  have hd := stream_integral_fderiv F G hF hG hD x
  rw [hi] at hd
  exact hd

private theorem stream_smooth_of_fderiv
    {Φ : Plane → ℝ} {A : Plane → Plane →L[ℝ] ℝ}
    (hA : ContDiff ℝ ∞ A)
    (hΦ : ∀ x, HasFDerivAt Φ (A x) x) :
    ContDiff ℝ ∞ Φ := by
  have hd : Differentiable ℝ Φ :=
    fun x => (hΦ x).differentiableAt
  have he : fderiv ℝ Φ = A :=
    funext fun x => (hΦ x).fderiv
  have h : ContDiff ℝ (∞ + 1) Φ := by
    rw [contDiff_succ_iff_fderiv, he]
    simp [hd, hA]
  simpa using h

theorem stream_primitive {ψ : Field} (hp : test univ ψ) :
    ∃ Φ : Plane → ℝ, ContDiff ℝ ∞ Φ ∧ perpTest Φ = ψ := by
  have hA : ContDiff ℝ ∞ (fun x => streamForm (ψ x)) :=
    streamForm.contDiff.comp hp.1
  obtain ⟨Φ, hΦ⟩ := stream_radial_primitive
    (fun x => streamForm (ψ x)) hA (stream_symmetric hp)
  refine ⟨Φ, stream_smooth_of_fderiv hA hΦ, ?_⟩
  funext x
  ext i
  fin_cases i
  · change -(fderiv ℝ Φ x (basis 1)) = ψ x 0
    rw [(hΦ x).fderiv, streamForm_apply]
    simp [basis]
  · change fderiv ℝ Φ x (basis 0) = ψ x 1
    rw [(hΦ x).fderiv, streamForm_apply]
    simp [basis]

end ExteriorFlow
