-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Gradient of a weak derivative and uniqueness up to null sets -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem grad_of_exists {Ω : Region} {v : Field} (hv : ∃ G, weakJac Ω v G) :
    weakJac Ω v (grad Ω v) := by
  unfold grad
  rw [dite_eq_left hv]
  exact hv.choose_spec

private theorem memLp_coord {ι : Type} [Fintype ι] {Ω : Region}
    {f : Plane → EuclideanSpace ℝ ι}
    (hf : MemLp f 2 (volume.restrict Ω)) (i : ι) :
    MemLp (fun x => f x i) 2 (volume.restrict Ω) := by
  have hc : Continuous (fun y : EuclideanSpace ℝ ι => y i) := by
    exact (EuclideanSpace.proj i).continuous
  refine hf.mono (hc.comp_aestronglyMeasurable hf.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x => PiLp.norm_apply_le (f x) i

private theorem memLp_scalarTest {Ω : Region} {φ : Plane → ℝ}
    (hφ : scalarTest Ω φ) :
    MemLp φ 2 (volume.restrict Ω) := by
  exact hφ.1.continuous.memLp_of_hasCompactSupport hφ.2.1

private theorem memLp_partialAt {Ω : Region} {φ : Plane → ℝ}
    (hφ : scalarTest Ω φ) (j : Fin 2) :
    MemLp (partialAt j φ) 2 (volume.restrict Ω) := by
  have hc : Continuous (partialAt j φ) := by
    unfold partialAt
    exact (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
  have hd : HasCompactSupport (fderiv ℝ φ) := by
    apply HasCompactSupport.fderiv
    exact hφ.2.1
  have hs : HasCompactSupport (partialAt j φ) := by
    change IsCompact (closure (Function.support (partialAt j φ)))
    change IsCompact (closure (Function.support (fderiv ℝ φ))) at hd
    refine IsCompact.of_isClosed_subset hd isClosed_closure (closure_mono ?_)
    intro x hx
    change partialAt j φ x ≠ 0 at hx
    change fderiv ℝ φ x ≠ 0
    intro hzero
    exact hx (by simp [partialAt, hzero])
  exact hc.memLp_of_hasCompactSupport hs

private theorem integrable_coord_mul {ι : Type} [Fintype ι] {Ω : Region}
    {f : Plane → EuclideanSpace ℝ ι} {g : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω)) (i : ι)
    (hg : MemLp g 2 (volume.restrict Ω)) :
    Integrable (fun x => f x i * g x) (volume.restrict Ω) := by
  exact (memLp_coord hf i).integrable_mul hg

theorem weakJac_sub {Ω : Region} {u v : Field} {A B : Plane → Matrix2}
    (hu : MemLp u 2 (volume.restrict Ω)) (hv : MemLp v 2 (volume.restrict Ω))
    (ha : weakJac Ω u A) (hb : weakJac Ω v B) :
    weakJac Ω (u-v) (A-B) := by
  refine ⟨ha.1.sub hb.1, ?_⟩
  intro φ hφ i j
  have hp := memLp_scalarTest hφ
  have hd := memLp_partialAt hφ j
  change (∫ x in Ω, (u x i - v x i) * partialAt j φ x) =
    -(∫ x in Ω, (A x (i,j) - B x (i,j)) * φ x)
  simp only [sub_mul]
  rw [integral_sub (integrable_coord_mul hu i hd)
      (integrable_coord_mul hv i hd),
    integral_sub (integrable_coord_mul ha.1 (i,j) hp)
      (integrable_coord_mul hb.1 (i,j) hp),
    ha.2 φ hφ i j, hb.2 φ hφ i j]
  ring

private theorem scalar_ae_eq_of_test_integrals {Ω : Region} (ho : IsOpen Ω)
    {f g : Plane → ℝ}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (h : ∀ φ, scalarTest Ω φ →
      (∫ x in Ω, f x * φ x) = ∫ x in Ω, g x * φ x) :
    f =ᵐ[volume.restrict Ω] g := by
  let μ : Measure Plane := volume.restrict Ω
  have hloc : LocallyIntegrableOn (fun x => f x - g x) Ω μ :=
    ((hf.sub hg).locallyIntegrable (by norm_num)).locallyIntegrableOn Ω
  have hz := ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (by
    intro φ hφ hc hs
    have ht : scalarTest Ω φ := by
      refine ⟨?_, by assumption, by assumption⟩
      assumption
    have hp := memLp_scalarTest ht
    have hi₁ : Integrable (fun x => φ x * f x) (volume.restrict Ω) :=
      hp.integrable_mul hf
    have hi₂ : Integrable (fun x => φ x * g x) (volume.restrict Ω) :=
      hp.integrable_mul hg
    have hi : (∫ x in Ω, φ x • (f x - g x)) = 0 := by
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub hi₁ hi₂, sub_eq_zero]
      simpa only [mul_comm] using h φ ht
    simpa only [μ, Measure.restrict_restrict ho.measurableSet, inter_self] using hi)
  have hzero : ∀ᵐ x ∂μ.restrict Ω, f x - g x = 0 := by
    rw [ae_restrict_iff' ho.measurableSet]
    exact hz
  have heq : f =ᵐ[μ.restrict Ω] g := by
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  simpa only [μ, Measure.restrict_restrict ho.measurableSet, inter_self] using heq

theorem weakJac_unique {Ω : Region} (ho : IsOpen Ω) {u : Field} {A B : Plane → Matrix2}
    (ha : weakJac Ω u A) (hb : weakJac Ω u B) : A =ᵐ[volume.restrict Ω] B := by
  have hcomp : ∀ i j : Fin 2,
      (fun x => A x (i,j)) =ᵐ[volume.restrict Ω] (fun x => B x (i,j)) := by
    intro i j
    apply scalar_ae_eq_of_test_integrals ho
      (memLp_coord ha.1 (i,j)) (memLp_coord hb.1 (i,j))
    intro φ hφ
    exact neg_injective ((ha.2 φ hφ i j).symm.trans (hb.2 φ hφ i j))
  have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i j : Fin 2, A x (i,j) = B x (i,j) :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hcomp i j
  filter_upwards [hall] with x hx
  ext ⟨i, j⟩
  exact hx i j

end ExteriorFlow
