-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.NoSlip

/-! # From weak velocity trace to smooth tests of its curl -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem curl_memLp_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Plane → E} (hf : MemLp f 2 volume) (L : E →L[ℝ] ℝ) :
    MemLp (fun x => L (f x)) 2 volume := by
  refine (hf.norm.const_mul ‖L‖).mono' ?_ ?_
  · exact L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  · exact ae_of_all _ (fun x => L.le_opNorm (f x))

private theorem curl_memLp_coord {ι : Type} [Fintype ι]
    {f : Plane → EuclideanSpace ℝ ι} (hf : MemLp f 2 volume) (i : ι) :
    MemLp (fun x => f x i) 2 volume := by
  exact curl_memLp_map hf (EuclideanSpace.proj i)

private theorem curl_memLp_scalarTest {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    MemLp φ 2 volume := by
  apply Continuous.memLp_of_hasCompactSupport
  · exact hφ.1.continuous
  · exact hφ.2.1

private theorem curl_memLp_partialAt {φ : Plane → ℝ} (hφ : scalarTest univ φ)
    (j : Fin 2) : MemLp (partialAt j φ) 2 volume := by
  have hd : MemLp (fderiv ℝ φ) 2 volume := by
    apply Continuous.memLp_of_hasCompactSupport
    · exact hφ.1.continuous_fderiv (by simp)
    · apply HasCompactSupport.fderiv
      exact hφ.2.1
  exact curl_memLp_map hd (ContinuousLinearMap.apply ℝ ℝ (basis j))

theorem curl_inner_perpTest (v : Field) (φ : Plane → ℝ) (x : Plane) :
    inner ℝ (v x) (perpTest φ x) =
      v x 1 * partialAt 0 φ x - v x 0 * partialAt 1 φ x := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  change inner ℝ (v x 0) (-partialAt 1 φ x) +
    inner ℝ (v x 1) (partialAt 0 φ x) = _
  simp only [Real.inner_apply]
  ring

theorem curl_pairing {v : Field} (hv : energySpace univ v)
    (hgrad : ∃ G, weakJac univ v G) {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    (∫ x, curl v x * φ x) = -dotIntegral univ v (perpTest φ) := by
  have hw := grad_of_exists hgrad
  have h10 := hw.2 φ hφ 1 0
  have h01 := hw.2 φ hφ 0 1
  have hG := hw.1
  have hV := hv.1
  simp only [Measure.restrict_univ] at h10 h01 hG hV
  have hφ₂ := curl_memLp_scalarTest hφ
  have hintG (i j : Fin 2) :
      Integrable (fun x => grad univ v x (i,j) * φ x) volume :=
    (curl_memLp_coord hG (i,j)).integrable_mul hφ₂
  have hintV (i j : Fin 2) :
      Integrable (fun x => v x i * partialAt j φ x) volume :=
    (curl_memLp_coord hV i).integrable_mul (curl_memLp_partialAt hφ j)
  simp only [curl, sub_mul, dotIntegral, Measure.restrict_univ, curl_inner_perpTest]
  rw [integral_sub (hintG 1 0) (hintG 0 1),
      integral_sub (hintV 1 0) (hintV 0 1), h10, h01]
  ring

end ExteriorFlow
