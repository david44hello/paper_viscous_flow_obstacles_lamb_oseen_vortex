-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.MeanValue
public import ExteriorFlow.CutoffPoint
public import ExteriorFlow.CompactJac
public import ExteriorFlow.GaussianSize
public import ExteriorFlow.Identification
public import ExteriorFlow.PerpSolenoidal
public import ExteriorFlow.ProjectionPair

/-! # Recovering the planar velocity from its vorticity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open Metric

private theorem gaussian_curl_test {φ : Plane → ℝ} (hφ : scalarTest univ φ)
    {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => inner ℝ (oseen t x) (perpTest φ x)) volume ∧
    (∫ x, gaussian t x * φ x) = -dotIntegral univ (oseen t) (perpTest φ) := by
  obtain ⟨h₁,h₂,h₃⟩ := smooth_component_test (smooth_oseen t ht) hφ 1 0
  obtain ⟨h₄,h₅,h₆⟩ := smooth_component_test (smooth_oseen t ht) hφ 0 1
  have he : (∫ x, gaussian t x * φ x) =
      ∫ x, jac (oseen t) x (1,0) * φ x - jac (oseen t) x (0,1) * φ x := by
    apply integral_congr_ae
    have hn : ∀ᵐ x : Plane ∂volume, x ≠ 0 := by simp [ae_iff]
    filter_upwards [hn] with x hx
    rw [← sub_mul,vortex_curl_pointwise ht hx]
  simp only [dotIntegral,Measure.restrict_univ,curl_inner_perpTest]
  refine ⟨h₂.sub h₅,?_⟩
  rw [he,integral_sub h₁ h₄, integral_sub h₂ h₅,h₃,h₆]
  ring

theorem total_curl_test {β : ℝ} {V : PathField} (hv : PlaneSolution β V)
    {t : ℝ} (ht : 0 < t) (hw : MemLp (totalCurl β V t) 2 volume) :
    DistributionalCurl (planeVelocity β V t) (totalCurl β V t) := by
  intro φ hφ
  obtain ⟨B,hB⟩ := scalarTest_abs_bound hφ
  have hi : Integrable (fun x => totalCurl β V t x * φ x) volume :=
    hw.integrable_mul (hφ.1.continuous.memLp_of_hasCompactSupport (p := 2) hφ.2.1)
  have hg := (integrable_mul_of_abs_bound (gaussian_mass t ht).1 hφ.1.continuous hB).const_mul β
  have hd : (fun x => totalCurl β V t x * φ x - β * (gaussian t x * φ x)) =
      (fun x => curl (V t) x * φ x) := by
    funext x
    unfold totalCurl
    ring
  obtain ⟨hint,hident⟩ := gaussian_curl_test hφ ht
  have h := integral_sub hi hg
  rw [hd, curl_pairing (hv.finite t ht) (hv.gradient t ht) hφ,
    integral_const_mul,hident] at h
  have hvint := integrable_field_inner (hv.finite t ht).1 (perp_energy hφ).1
  change Integrable (fun x => inner ℝ (V t x) (perpTest φ x)) (volume.restrict univ) at hvint
  rw [Measure.restrict_univ] at hvint
  simp only [dotIntegral,Measure.restrict_univ,planeVelocity,Pi.add_apply,Pi.smul_apply,
    inner_add_left,real_inner_smul_left] at h ⊢
  rw [integral_add (hint.const_mul β) hvint, integral_const_mul]
  linarith only [h]

theorem velocity_is_biot (hh : HodgeTheory) {β : ℝ} {V : PathField}
    (hv : PlaneSolution β V) {t : ℝ} (ht : 0 < t)
    (hw : MemLp (totalCurl β V t) 1 volume) (hw' : MemLp (totalCurl β V t) ⊤ volume) :
    planeVelocity β V t =ᵐ[volume] biot (totalCurl β V t) := by
  have hi := memLp_one_iff_integrable.mp hw
  have hu : MemLp (totalCurl β V t) 2 volume := by
    have hpow := (curl_size (hv.gradient t ht)).1
    obtain ⟨_,_,h⟩ := gaussian_size
    exact ((h _ ht).1.const_smul β).add hpow
  obtain ⟨hb,hc⟩ := hh.kernel _ hi hw'
  apply equal_of_mean_difference ht (hv.finite t ht) hi
  apply hh.mean _ _ _ (hv.equation.1 t ht) hb
  · intro φ hφ
    exact neg_injective ((total_curl_test hv ht hu φ hφ).symm.trans (hc φ hφ))
  · intro x R hR
    have hI := (vortex_mass x ht hR).1
    exact ⟨(hI.smul β).add (finite_energy_mass (hv.finite t ht) x hR).1,
      (biot_mass hi x hR).1⟩

end ExteriorFlow
