-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Differences of smooth vortex fields are solenoidal -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem smooth_solenoidal_sub {Ω : Region} {u v : Field}
    (hu : Continuous u) (hv : Continuous v)
    (hs : solenoidal Ω u) (ht : solenoidal Ω v) : solenoidal Ω (u-v) := by
  intro φ hφ
  have hd : Continuous (fderiv ℝ φ) :=
    hφ.1.continuous_fderiv (by simp)
  have hdc : HasCompactSupport (fderiv ℝ φ) := by
    apply HasCompactSupport.fderiv
    exact hφ.2.1
  have hint (w : Field) (hw : Continuous w) :
      IntegrableOn (fun x => ∑ i, w x i * partialAt i φ x) Ω := by
    have hi (i : Fin 2) :
        Integrable (fun x => w x i * partialAt i φ x) := by
      have hcoord : Continuous (fun y : Plane => y i) := by
        apply PiLp.continuous_apply
      have hp : Continuous (partialAt i φ) := by
        unfold partialAt
        exact hd.clm_apply continuous_const
      have hc : Continuous (fun x => w x i * partialAt i φ x) :=
        (hcoord.comp hw).mul hp
      apply hc.integrable_of_hasCompactSupport
      unfold HasCompactSupport tsupport at hdc ⊢
      refine hdc.of_isClosed_subset isClosed_closure (closure_mono ?_)
      intro x hx
      change w x i * fderiv ℝ φ x (basis i) ≠ 0 at hx
      change fderiv ℝ φ x ≠ 0
      intro heq
      exact hx (by simp [heq])
    apply Integrable.integrableOn
    simp only [Fin.sum_univ_two]
    exact (hi 0).add (hi 1)
  have heq :
      (fun x => ∑ i, (u-v) x i * partialAt i φ x) =
        (fun x => (∑ i, u x i * partialAt i φ x) -
          ∑ i, v x i * partialAt i φ x) := by
    funext x
    change (∑ i, (u x i - v x i) * partialAt i φ x) = _
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [heq, integral_sub (hint u hu) (hint v hv), hs φ hφ, ht φ hφ, sub_zero]

end ExteriorFlow
