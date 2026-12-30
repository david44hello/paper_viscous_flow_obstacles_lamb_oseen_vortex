-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip

/-! # Rotated gradients of compact smooth tests are admissible -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace ExteriorFlow

private theorem perp_compact_of_zero {E F : Type} [Zero E] [Zero F]
    {f : Plane → E} {g : Plane → F} (hf : HasCompactSupport f)
    (h : ∀ x, f x = 0 → g x = 0) : HasCompactSupport g := by
  change IsCompact (closure (Function.support f)) at hf
  change IsCompact (closure (Function.support g))
  refine hf.of_isClosed_subset isClosed_closure (closure_mono ?_)
  intro x hx
  change g x ≠ 0 at hx
  change f x ≠ 0
  exact fun he => hx (h x he)

private theorem perp_smooth_fderiv {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fderiv ℝ f) := by
  exact hf.fderiv_right (by simp)

private theorem perp_compact_fderiv {f : Plane → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fderiv ℝ f) := by
  apply HasCompactSupport.fderiv
  exact hf

private theorem perp_smooth_partial {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (i : Fin 2) : ContDiff ℝ ∞ (partialAt i f) := by
  change ContDiff ℝ ∞ (fun x => fderiv ℝ f x (basis i))
  exact (perp_smooth_fderiv hf).clm_apply
    (contDiff_const : ContDiff ℝ ∞ (fun _ : Plane => basis i))

private theorem perp_compact_partial {f : Plane → ℝ} (hf : HasCompactSupport f)
    (i : Fin 2) : HasCompactSupport (partialAt i f) := by
  refine perp_compact_of_zero (perp_compact_fderiv hf) ?_
  intro x hx
  simp [partialAt, hx]

private theorem perp_integrable_mul {f g : Plane → ℝ}
    (hf : Continuous f) (hk : HasCompactSupport f) (hg : Continuous g) :
    Integrable (fun x => f x * g x) volume := by
  apply (hf.mul hg).integrable_of_hasCompactSupport
  refine perp_compact_of_zero hk ?_
  intro x hx
  change f x * g x = 0
  rw [hx, zero_mul]

private theorem perp_partial_partial {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 2) (x : Plane) :
    partialAt i (partialAt j f) x =
      fderiv ℝ (fderiv ℝ f) x (basis i) (basis j) := by
  let L : (Plane →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (basis j)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (perp_smooth_fderiv hf).differentiable (by simp) x
  have he := (L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  exact congrArg (fun T : Plane →L[ℝ] ℝ => T (basis i)) he

private theorem perp_mixed_partial {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f)
    (i j : Fin 2) :
    partialAt i (partialAt j f) = partialAt j (partialAt i f) := by
  funext x
  rw [perp_partial_partial hf i j x, perp_partial_partial hf j i x]
  have hs : IsSymmSndFDerivAt ℝ f x :=
    hf.contDiffAt.isSymmSndFDerivAt (by simp)
  exact hs (basis i) (basis j)

private theorem perp_integral_by_parts {f g : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f)
    (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    (∫ x, f x * partialAt i g x) =
      -(∫ x, partialAt i f x * g x) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by simp)
  have hdg : Differentiable ℝ g := hg.differentiable (by simp)
  have hfg := perp_integrable_mul hf.continuous hk hg.continuous
  have hfg' := perp_integrable_mul hf.continuous hk
    (perp_smooth_partial hg i).continuous
  have hf'g := perp_integrable_mul (perp_smooth_partial hf i).continuous
    (perp_compact_partial hk i) hg.continuous
  unfold partialAt at hfg' hf'g ⊢
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  all_goals
    first
    | assumption
    | exact fun x _ => hdf x
    | exact fun x _ => hdg x

private theorem perp_memLp {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    MemLp (fun x => !₂[-partialAt 1 φ x, partialAt 0 φ x]) 2
      (volume.restrict (univ : Region)) := by
  let u : Field := fun x => !₂[-partialAt 1 φ x, partialAt 0 φ x]
  have hu : Continuous u := by
    let e₀ : Plane := !₂[1, 0]
    let e₁ : Plane := !₂[0, 1]
    have hu_eq : u = fun x =>
        (-partialAt 1 φ x) • e₀ + (partialAt 0 φ x) • e₁ := by
      funext x
      ext i
      fin_cases i
      · change -partialAt 1 φ x =
          (-partialAt 1 φ x) * 1 + (partialAt 0 φ x) * 0
        simp
      · change partialAt 0 φ x =
          (-partialAt 1 φ x) * 0 + (partialAt 0 φ x) * 1
        simp
    have h₀ : Continuous (fun x => (-partialAt 1 φ x) • e₀) :=
      (perp_smooth_partial hφ.1 1).continuous.neg.smul continuous_const
    have h₁ : Continuous (fun x => (partialAt 0 φ x) • e₁) :=
      (perp_smooth_partial hφ.1 0).continuous.smul continuous_const
    rw [hu_eq]
    exact h₀.add h₁
  have hk : HasCompactSupport u := by
    refine perp_compact_of_zero (perp_compact_fderiv hφ.2.1) ?_
    intro x hx
    ext i
    fin_cases i
    · change -partialAt 1 φ x = 0
      simp [partialAt, hx]
    · change partialAt 0 φ x = 0
      simp [partialAt, hx]
  rw [Measure.restrict_univ]
  change MemLp u 2 volume
  apply Continuous.memLp_of_hasCompactSupport
  all_goals assumption

private theorem perp_solenoidal {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    solenoidal univ (fun x => !₂[-partialAt 1 φ x, partialAt 0 φ x]) := by
  intro ζ hζ
  have hint (i j : Fin 2) :
      Integrable (fun x => partialAt i φ x * partialAt j ζ x) volume :=
    perp_integrable_mul (perp_smooth_partial hφ.1 i).continuous
      (perp_compact_partial hφ.2.1 i) (perp_smooth_partial hζ.1 j).continuous
  have h10 := perp_integral_by_parts hφ.1 hφ.2.1
    (perp_smooth_partial hζ.1 0) 1
  have h01 := perp_integral_by_parts hφ.1 hφ.2.1
    (perp_smooth_partial hζ.1 1) 0
  rw [perp_mixed_partial hζ.1 1 0] at h10
  have heq := h10.symm.trans h01
  have hneg : Integrable
      (fun x => -(partialAt 1 φ x * partialAt 0 ζ x)) volume :=
    (hint 1 0).neg
  rw [Measure.restrict_univ]
  simp only [Fin.sum_univ_two]
  change (∫ x, -partialAt 1 φ x * partialAt 0 ζ x +
    partialAt 0 φ x * partialAt 1 ζ x) = 0
  simp only [neg_mul]
  rw [integral_add hneg (hint 0 1), integral_neg, heq, neg_add_cancel]

theorem perp_energy {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    energySpace univ (fun x => !₂[-partialAt 1 φ x, partialAt 0 φ x]) := by
  exact ⟨perp_memLp hφ, perp_solenoidal hφ⟩

end ExteriorFlow
