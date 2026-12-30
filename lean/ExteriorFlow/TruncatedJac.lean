-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.CompactJac

/-! # Jacobian and smoothness of the truncated velocity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma truncated_integrable_coord_mul {ι : Type} [Fintype ι] {Ω : Region}
    {f : Plane → EuclideanSpace ℝ ι} {g : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (i : ι)
    (hg : MemLp g 2 (volume.restrict Ω)) :
    Integrable (fun x => f x i * g x) (volume.restrict Ω) := by
  let A : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    { toFun := fun x => x i
      map_add' := by
        intro x y
        rfl
      map_smul' := by
        intro a x
        rfl }
  let L := A.toContinuousLinearMap
  have hprod : MemLp ((fun x => ‖f x‖) * (fun x => ‖g x‖)) 1
      (volume.restrict Ω) :=
    hf.norm.mul hg.norm
  have hi : Integrable (fun x => ‖f x‖ * ‖g x‖) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp hprod
  change Integrable (fun x => L (f x) * g x) (volume.restrict Ω)
  refine (hi.const_mul ‖L‖).mono'
    ((L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable).mul
      hg.aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [norm_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _)

private lemma truncated_memLp_test {Ω : Region} {φ : Plane → ℝ}
    (hφ : scalarTest Ω φ) :
    MemLp φ 2 (volume.restrict Ω) := by
  have h : MemLp φ 2 volume :=
    hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1
  exact h.mono_measure Measure.restrict_le_self

private lemma truncated_memLp_partial {Ω : Region} {φ : Plane → ℝ}
    (hφ : scalarTest Ω φ) (j : Fin 2) :
    MemLp (partialAt j φ) 2 (volume.restrict Ω) := by
  have hd : Continuous (fderiv ℝ φ) :=
    hφ.1.continuous_fderiv (by simp)
  have hc : Continuous (partialAt j φ) :=
    hd.clm_apply continuous_const
  have hk : HasCompactSupport (partialAt j φ) := by
    have hK : IsCompact (tsupport φ) := hφ.2.1
    have hclosed : IsClosed (tsupport φ) := isClosed_closure
    change IsCompact (closure (Function.support (partialAt j φ)))
    refine hK.of_isClosed_subset isClosed_closure
      (closure_minimal ?_ hclosed)
    intro x hx
    by_contra hn
    have he : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds
        (show x ∈ (tsupport φ)ᶜ from hn)] with y hy
      by_contra hne
      exact hy (subset_closure (show y ∈ Function.support φ from hne))
    have he' : fderiv ℝ φ x = fderiv ℝ (fun _ : Plane => (0 : ℝ)) x :=
      he.fderiv_eq
    change partialAt j φ x ≠ 0 at hx
    apply hx
    simp [partialAt, he']
  have h : MemLp (partialAt j φ) 2 volume :=
    hc.memLp_of_hasCompactSupport hk
  exact h.mono_measure Measure.restrict_le_self

theorem smooth_sum_weakJac {Ω : Region} {v f : Field}
    (hv : MemLp v 2 (volume.restrict Ω)) (hg : ∃ G, weakJac Ω v G)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) f)
    (hj : MemLp (jac f) 2 (volume.restrict Ω)) :
    weakJac Ω (f+v) (jac f + grad Ω v) := by
  have hF := smooth_weakJac hf hj
  have hG := grad_of_exists hg
  refine ⟨hj.add hG.1, ?_⟩
  intro φ hφ i j
  have hu : scalarTest univ φ :=
    ⟨hφ.1, hφ.2.1, subset_univ _⟩
  obtain ⟨hfr, hfl, _⟩ := smooth_component_test hf hu i j
  have hvl := truncated_integrable_coord_mul hv i
    (truncated_memLp_partial hφ j)
  have hvr := truncated_integrable_coord_mul hG.1 (i,j)
    (truncated_memLp_test hφ)
  change (∫ x in Ω, (f x i + v x i) * partialAt j φ x) =
    -(∫ x in Ω, (jac f x (i,j) + grad Ω v x (i,j)) * φ x)
  simp only [add_mul]
  rw [integral_add hfl.integrableOn hvl,
      integral_add hfr.integrableOn hvr,
      hF.2 φ hφ i j, hG.2 φ hφ i j]
  ring

end ExteriorFlow
