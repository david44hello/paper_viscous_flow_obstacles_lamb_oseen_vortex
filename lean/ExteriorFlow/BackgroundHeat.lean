-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.BackgroundDiff
public import ExteriorFlow.TimeVortex
public import ExteriorFlow.LaplacianPair
public import ExteriorFlow.ParametricPair
public import ExteriorFlow.FreezeGradient

/-! # The truncated vortex solves the weak heat equation with the stated remainder -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ}

private theorem laplacian_integrable {φ u : Field} (hφ : test Ω φ)
    (hu : ContDiff ℝ ∞ u) :
    Integrable (fun x => inner ℝ
      (∑ i, fderiv ℝ (fun y => fderiv ℝ u y (basis i)) x (basis i)) (φ x))
      (volume.restrict Ω) := by
  have hc : Continuous (fun x => ∑ i,
      fderiv ℝ (fun y => fderiv ℝ u y (basis i)) x (basis i)) := by
    apply continuous_finsetSum
    intro i _
    have hv : ContDiff ℝ ∞ (fun y => fderiv ℝ u y (basis i)) :=
      (hu.fderiv_right (by simp)).clm_apply contDiff_const
    exact (hv.fderiv_right (m := ∞) (by simp)).continuous.clm_apply continuous_const
  refine Integrable.restrict ((hc.inner hφ.1.continuous).integrable_of_hasCompactSupport ?_)
  change IsCompact (closure _)
  have hk : IsCompact (tsupport φ) := hφ.2.1
  apply hk.of_isClosed_subset isClosed_closure
  apply closure_mono
  intro x hx
  exact fun he => hx (by simp [show φ x = 0 from he])

theorem background_heat {Ω : Region} {χ : Plane → ℝ} (hχ : Cutoff Ω χ) :
    BackgroundHeat Ω χ := by
  have eqn (φ : Field) (hφ : test Ω φ) (t : ℝ) (ht : 0 ≤ t) :
      dotIntegral Ω (jac (truncated χ t)) (jac φ) + dotIntegral Ω (remainder χ t) φ =
      - dotIntegral Ω (fun x => deriv (fun r => truncated χ r x) t) φ := by
    have hsm := smooth_truncated hχ ht
    have he := laplacian_pair hsm hφ
    have hi := (differentiate_test (smooth_background hχ) hφ t ht).1
    unfold dotIntegral at he ⊢
    simp only [remainder, inner_sub_left]
    rw [integral_sub (laplacian_integrable hφ hsm) hi, he]
    ring
  refine background_heat_of_deriv ?_ ?_
  · intro φ hφ t ht
    rw [eqn φ hφ t ht, neg_neg]
    exact (differentiate_test (smooth_background hχ) hφ t ht).2.1
  · intro φ hφ t ht
    apply (differentiate_test (smooth_background hχ) hφ t ht).2.2.neg.continuousWithinAt.congr
    · exact fun s hs => eqn φ hφ s hs
    · exact eqn φ hφ t ht

end ExteriorFlow
