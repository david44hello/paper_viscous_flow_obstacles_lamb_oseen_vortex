-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Uniform approximation by smooth compactly supported scalar tests -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ContDiff
noncomputable section
namespace ExteriorFlow

private lemma truncate_error (a δ : ℝ) (hδ : 0 < δ) :
    |a - (max (a - δ) 0 + min (a + δ) 0)| ≤ δ := by
  rw [abs_le, max_def, min_def]
  split_ifs <;> constructor <;> linarith

private lemma truncate_zero (a δ : ℝ) (ha : |a| < δ) :
    max (a - δ) 0 + min (a + δ) 0 = 0 := by
  obtain ⟨h₁, h₂⟩ := abs_lt.mp ha
  rw [max_eq_right (show a - δ ≤ 0 by linarith),
      min_eq_right (show 0 ≤ a + δ by linarith), add_zero]

theorem dense_scalar_tests {f : Plane → ℝ} (hf : Continuous f)
    (hv : Tendsto f (cocompact Plane) (𝓝 0)) (ε : ℝ) (he : 0 < ε) :
    ∃ φ, scalarTest univ φ ∧ ∀ x, |f x - φ x| ≤ ε := by
  have he' : 0 < ε / 2 := half_pos he
  let g : Plane → ℝ := fun x =>
    max (f x - ε / 2) 0 + min (f x + ε / 2) 0
  have hg : Continuous g := by
    unfold g
    fun_prop
  have hsmall : f ⁻¹' Metric.ball (0 : ℝ) (ε / 2) ∈ cocompact Plane :=
    hv (Metric.ball_mem_nhds _ he')
  obtain ⟨K, hK, hout⟩ := mem_cocompact.mp hsmall
  have hgK : Function.support g ⊆ K := by
    intro x hx
    by_contra hxK
    have hfx : f x ∈ Metric.ball (0 : ℝ) (ε / 2) :=
      hout (show x ∈ Kᶜ from hxK)
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hfx
    exact hx (truncate_zero (f x) (ε / 2) hfx)
  obtain ⟨φ, hφ, happrox, hsub⟩ :=
    Continuous.exists_contDiff_approx ⊤ hg
      (show Continuous (fun _ : Plane => ε / 2) from continuous_const)
      (fun _ => he')
  have hc : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal (hsub.trans hgK) hK.isClosed)
  refine ⟨φ, ⟨hφ, hc, Set.subset_univ _⟩, ?_⟩
  intro x
  have hfg : dist (f x) (g x) ≤ ε / 2 := by
    rw [Real.dist_eq]
    exact truncate_error (f x) (ε / 2) he'
  have hgφ : dist (g x) (φ x) ≤ ε / 2 := by
    rw [dist_comm]
    exact (happrox x).le
  calc
    |f x - φ x| = dist (f x) (φ x) := (Real.dist_eq _ _).symm
    _ ≤ dist (f x) (g x) + dist (g x) (φ x) := dist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hfg hgφ
    _ = ε := add_halves ε

end ExteriorFlow
