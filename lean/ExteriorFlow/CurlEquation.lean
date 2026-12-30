-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.PlanePowers
public import ExteriorFlow.LinearPlane
public import ExteriorFlow.PerpAdmissible
public import ExteriorFlow.GradientCurl
public import ExteriorFlow.PairWedge
public import ExteriorFlow.TestForm
public import ExteriorFlow.EnergySetup
public import ExteriorFlow.OseenGradient

/-! # Testing the velocity equation by rotated gradients -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem curl_transport_pair {φ : Plane → ℝ} (hp : scalarTest univ φ)
    {u : Field} {w : Plane → ℝ} (hs : solenoidal univ u)
    (hu : MemLp u 4 volume) (hg : ∃ G, weakJac univ u G) (hw : MemLp w 2 volume)
    (he : DistributionalCurl u w) (hi : PlaneByParts) :
    dotIntegral univ (fun x => tensor (u x) (u x)) (jac (perpTest φ)) =
      -dotIntegral univ (fun x => w x • u x) (scalarGradient φ) := by
  have hd := test_perp hp
  have hd4 : MemLp (perpTest φ) 4 volume :=
    hd.1.continuous.memLp_of_hasCompactSupport hd.2.1
  have hD : weakJac univ (perpTest φ) (jac (perpTest φ)) := compact_weakJac hd.1 hd.2.1
  have hJ := grad_of_exists hg
  have hJ₂ := hJ.1
  rw [Measure.restrict_univ] at hJ₂
  have hzero := hi (perpTest φ) u u _ _ (perp_energy hp).2 hd4 hu hu hJ hJ
  have hm := hi u (perpTest φ) u _ _ hs hu hd4 hu hD hJ
  have hrot : (fun x => (!₂[perpTest φ x 1,-perpTest φ x 0] : Plane)) = scalarGradient φ := by
    funext x
    simp [perpTest,scalarGradient]
  have heq := transport_wedge hu hd4 hJ₂ (w := w) (distributional_curl_agrees hu hg hw he)
  rw [hrot] at heq
  linarith only [hzero,hm,heq]

theorem PlaneSolution.fullGradient {β : ℝ} {V : PathField} (hv : PlaneSolution β V)
    (r : ℝ) (hr : 0 < r) : ∃ G, weakJac univ (planeVelocity β V r) G := by
  have hs := smooth_oseen r hr
  have hi : MemLp (jac (β • oseen r)) 2 (volume.restrict univ) := by
    rw [Measure.restrict_univ,jac_smul hs]
    exact (oseen_gradient hr).const_smul β
  exact ⟨_,smooth_sum_weakJac (f := β • oseen r) (hv.finite _ hr).1
    (hv.gradient _ hr) (hs.const_smul β) hi⟩

theorem curl_heat {β : ℝ} {V : PathField} (hi : PlaneByParts)
    (hv : PlaneSolution β V) (hu : LpPower 4 (-(1:ℝ)/4) (planeVelocity β V)) :
    ScalarHeat (totalCurl β V) (physicalFlux (totalCurl β V) (planeVelocity β V)) := by
  let U := planeVelocity β V
  let W := totalCurl β V
  have hw := plane_curl_power hv
  have hc (t : ℝ) (ht : 0 < t) := total_curl_test hv ht (hw.finite ht)
  refine ⟨U,fun t ht => ⟨hc t ht,hu.finite ht,hv.fullGradient t ht⟩,?_⟩
  intro φ hp s hs t ht
  let f := fun r => dotIntegral univ (fun x => tensor (U r x) (U r x)) (jac (perpTest φ)) -
    dotIntegral univ (grad univ (U r)) (jac (perpTest φ))
  let g := fun r => dotIntegral univ (physicalFlux W U r) (scalarGradient φ) +
    dotIntegral univ (grad univ (U r)) (jac (perpTest φ))
  have ht' := hs.trans ht
  obtain ⟨hint,hweak⟩ := hv.equation.2 _ (test_perp hp) _ hs _ ht' ht.le
  have heq : EqOn (fun r => - f r) g (uIcc s t) := by
    rw [uIcc_of_le ht.le]
    intro r hr
    have hr' := hs.trans_le hr.1
    have h := curl_transport_pair hp (hv.equation.1 r hr') (hu.finite hr')
      (hv.fullGradient _ hr') (hw.finite hr') (hc r hr') hi
    change dotIntegral univ (fun x => tensor (U r x) (U r x)) (jac (perpTest φ)) =
      -dotIntegral univ (physicalFlux W U r) (scalarGradient φ) at h
    dsimp only [f,g]
    rw [h]
    ring
  have hf : IntervalIntegrable f volume s t := hint
  refine ⟨hf.neg.congr (heq.mono uIoc_subset_uIcc),?_⟩
  change scalarPair (W t) φ - scalarPair (W s) φ = ∫ r in s..t, g r
  change dotIntegral univ (U t) (perpTest φ) - dotIntegral univ (U s) (perpTest φ) =
    ∫ r in s..t, f r at hweak
  unfold scalarPair W
  rw [hc t ht' _ hp, hc s hs _ hp, ← intervalIntegral.integral_congr heq,
    intervalIntegral.integral_neg, ← hweak]
  dsimp only [U]
  ring

end ExteriorFlow
