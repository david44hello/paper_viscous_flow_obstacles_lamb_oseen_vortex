-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.CurlTrace
public import ExteriorFlow.PerpSolenoidal
public import ExteriorFlow.ProjectionPair
public import ExteriorFlow.Witness
public import ExteriorFlow.Limits

/-! # Uniqueness of a finite-energy solenoidal field with given curl -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem tests_of_streams (hd : DenseStreams) : DenseTests univ := by
  intro u hu ε he
  obtain ⟨φ,hφ,ht,hb⟩ := hd u hu ε he
  exact ⟨_,ht,perp_energy hφ,hb⟩

/-- Testing against the dense family avoids an assumption identifying the
Biot–Savart transform of a Gaussian when recovering the perturbation. -/
theorem zero_of_curl (hd : DenseStreams) {u : Field} (hu : energySpace univ u)
    (hg : ∃ G, weakJac univ u G) (hz : curl u =ᵐ[volume] 0) :
    u =ᵐ[volume] 0 := by
  have htest (φ : Plane → ℝ) (hφ : scalarTest univ φ) :
      dotIntegral univ u (perpTest φ) = 0 := by
    have hh := curl_pairing hu hg hφ
    have he : (∫ x, curl u x * φ x) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with x hx
      simp [hx]
    linarith
  have hself : dotIntegral univ u u = size univ 2 u ^ 2 := by
    rw [dotIntegral_eq_inner hu.1 hu.1,real_inner_self_eq_norm_sq,norm_toLp_eq_size hu.1]
  have hsize : size univ 2 u = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (size_nonneg univ 2 u) (Ne.symm hn)
    obtain ⟨φ,hφ,_,hb⟩ := hd _ hu _ hp
    have h := pairing_difference hu hu (perp_energy hφ)
    change |dotIntegral univ u u - dotIntegral univ u (perpTest φ)| ≤
      size univ 2 u * size univ 2 (u - perpTest φ) at h
    rw [hself,htest φ hφ,sub_zero,abs_of_nonneg (sq_nonneg _),sq] at h
    exact (not_lt_of_ge h) (mul_lt_mul_of_pos_left hb hp)
  have heq := pairing_zero hu (zero_energySpace univ) (by simp [hsize])
  simpa using heq

theorem vanishing_after_ggl (hd : DenseStreams) {β : ℝ} {V : PathField}
    (hv : PlaneSolution β V)
    (hw : ∀ t > 0, totalCurl β V t =ᵐ[volume] (fun x => β * gaussian t x)) :
    SameFlow univ (Ioi 0) V 0 := by
  intro t ht
  have ht0 : 0 < t := ht
  rw [Measure.restrict_univ,Pi.zero_apply]
  refine zero_of_curl hd (hv.finite t ht0) (hv.gradient t ht0) ?_
  filter_upwards [hw t ht0] with x hx
  change β * gaussian t x + curl (V t) x = β * gaussian t x at hx
  exact add_left_cancel (hx.trans (add_zero _).symm)

end ExteriorFlow
