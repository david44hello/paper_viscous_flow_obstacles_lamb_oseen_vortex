-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.FormSub
public import ExteriorFlow.ScalarDiff

/-! # Adding a smooth background to a finite energy solenoidal field -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem sum_partial_continuous {φ : Plane → ℝ}
    (hφ : scalarTest univ φ) (i : Fin 2) :
    Continuous (partialAt i φ) := by
  have hd : Continuous (fderiv ℝ φ) :=
    hφ.1.continuous_fderiv (by simp)
  exact hd.clm_apply continuous_const

private theorem sum_test_compact {φ : Plane → ℝ}
    (hφ : scalarTest univ φ) (g : Plane → ℝ)
    (hg : ∀ x, fderiv ℝ φ x = 0 → g x = 0) :
    HasCompactSupport g := by
  have hk : HasCompactSupport (fderiv ℝ φ) := by
    apply HasCompactSupport.fderiv
    exact hφ.2.1
  have hsub : Function.support g ⊆ Function.support (fderiv ℝ φ) := by
    intro x hx hzero
    exact hx (hg x hzero)
  change IsCompact (closure (Function.support g))
  change IsCompact (closure (Function.support (fderiv ℝ φ))) at hk
  exact hk.of_isClosed_subset isClosed_closure (closure_mono hsub)

private theorem sum_memLp_coord {Ω : Region} {v : Field}
    (hv : MemLp v 2 (volume.restrict Ω)) (i : Fin 2) :
    MemLp (fun x => v x i) 2 (volume.restrict Ω) := by
  let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
  change MemLp (fun x => L (v x)) 2 (volume.restrict Ω)
  refine (hv.norm.const_mul ‖L‖).mono ?_ ?_
  · exact L.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable
  · filter_upwards with x
    change ‖L (v x)‖ ≤ ‖‖L‖ * ‖v x‖‖
    exact (L.le_opNorm (v x)).trans (Real.le_norm_self _)

private theorem sum_integrable_div_continuous {Ω : Region} {u : Field} {φ : Plane → ℝ}
    (hu : Continuous u) (hφ : scalarTest univ φ) :
    Integrable (fun x => ∑ i, u x i * partialAt i φ x)
      (volume.restrict Ω) := by
  have hi (i : Fin 2) :
      Integrable (fun x => u x i * partialAt i φ x)
        (volume.restrict Ω) := by
    let L : Plane →L[ℝ] ℝ := EuclideanSpace.proj i
    have hc : Continuous (fun x => u x i * partialAt i φ x) :=
      (L.continuous.comp hu).mul (sum_partial_continuous hφ i)
    apply hc.integrable_of_hasCompactSupport
    apply sum_test_compact hφ
    intro x hx
    simp [partialAt, hx]
  simp only [Fin.sum_univ_two]
  exact (hi 0).add (hi 1)

private theorem sum_integrable_div_energy {Ω : Region} {v : Field} {φ : Plane → ℝ}
    (hv : MemLp v 2 (volume.restrict Ω))
    (hφ : scalarTest univ φ) :
    Integrable (fun x => ∑ i, v x i * partialAt i φ x)
      (volume.restrict Ω) := by
  have hi (i : Fin 2) :
      Integrable (fun x => v x i * partialAt i φ x)
        (volume.restrict Ω) := by
    have hp : MemLp (partialAt i φ) 2 (volume.restrict Ω) := by
      apply (sum_partial_continuous hφ i).memLp_of_hasCompactSupport
      apply sum_test_compact hφ
      intro x hx
      simp [partialAt, hx]
    exact (sum_memLp_coord hv i).integrable_mul hp
  simp only [Fin.sum_univ_two]
  exact (hi 0).add (hi 1)

theorem plane_solenoidal_sum {Ω : Region} {u v : Field} (hu : Continuous u) (hs : solenoidal Ω u)
    (hv : energySpace Ω v) (β : ℝ) :
    solenoidal Ω (β • u + v) := by
  intro φ hφ
  have huInt := sum_integrable_div_continuous (Ω := Ω) hu hφ
  have hvInt := sum_integrable_div_energy hv.1 hφ
  have hsum (x : Plane) :
      (∑ i, (β • u + v) x i * partialAt i φ x) =
        β * (∑ i, u x i * partialAt i φ x) +
          ∑ i, v x i * partialAt i φ x := by
    change (∑ i, (β * u x i + v x i) * partialAt i φ x) = _
    simp only [add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [hsum]
  rw [integral_add (huInt.const_mul β) hvInt, integral_const_mul,
    hs φ hφ, hv.2 φ hφ, mul_zero, add_zero]

end ExteriorFlow
