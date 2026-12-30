-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.TimePowers
public import ExteriorFlow.Conclusion

/-! # Plane velocity and total vorticity bounds at the energy exponents -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {β : ℝ} {V : PathField}

theorem plane_energy_bounds (hv : PlaneSolution β V) :
    LpPower 2 0 V ∧ LpPower 2 (-(1:ℝ)/2) (fun t => grad univ (V t)) := by
  obtain ⟨K,hK,h⟩ := hv.bounded
  constructor
  · refine ⟨K,hK,?_⟩
    intro t ht
    have hm := (hv.finite t ht).1
    have he := (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _)
      (size_nonneg _ _ _))).trans (h t ht)
    norm_num [size] at he hm ⊢
    exact ⟨hm,he⟩
  · refine ⟨K,hK,?_⟩
    intro t ht
    have hm := (grad_of_exists (hv.gradient t ht)).1
    have he := (le_add_of_nonneg_left (size_nonneg _ _ _)).trans (h t ht)
    rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow,
      ← div_eq_mul_inv]
    norm_num [size] at hm he
    exact ⟨hm,(le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr (by rw [mul_comm]; exact he)⟩

theorem plane_form (hv : PlaneSolution β V) {t : ℝ} (ht : 0 < t) : formSpace univ (V t) := by
  refine ⟨hv.finite t ht, hv.gradient t ht, ?_⟩
  simpa using grad_of_exists (hv.gradient t ht)

theorem plane_velocity_power (hi : Interpolation univ) (hv : PlaneSolution β V)
    {p : ℝ} (hp : 2 ≤ p) :
    LpPower (ENNReal.ofReal p) (1/p-1/2) V := by
  obtain ⟨C,hC,hI⟩ := hi p hp
  obtain ⟨⟨M,hM,hm⟩,⟨N,hN,hn⟩⟩ := plane_energy_bounds hv
  let a := 2/p
  have hp' : 0 < p := by linarith
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ((div_le_one hp').mpr hp)
  refine ⟨C*(M^a*N^(1-a)),by positivity,?_⟩
  intro t ht
  obtain ⟨hf,he⟩ := hI _ (plane_form hv ht)
  rw [Measure.restrict_univ] at hf
  refine ⟨hf,?_⟩
  have hv₂ : size univ 2 (V t) ≤ M := by simpa [size] using (hm t ht).2
  have hg : size univ 2 (grad univ (V t)) ≤ N * t ^ (-(1:ℝ)/2) := by
    simpa [size] using (hn t ht).2
  rw [size,Measure.restrict_univ] at he
  apply he.trans
  calc
    _ ≤ C * (M^a * (N * t ^ (-(1:ℝ)/2))^(1-a)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      exact mul_le_mul (Real.rpow_le_rpow (size_nonneg _ _ _) hv₂ ha)
        (Real.rpow_le_rpow (size_nonneg _ _ _) hg hb)
        (Real.rpow_nonneg (size_nonneg _ _ _) _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hN.le (by positivity), ← Real.rpow_mul ht.le,
        show -(1:ℝ)/2 * (1-a) = 1/p-1/2 by unfold a; ring]
      ring

theorem plane_curl_power (hv : PlaneSolution β V) :
    LpPower 2 (-(1:ℝ)/2) (totalCurl β V) := by
  have hc : LpPower 2 (-(1:ℝ)/2) (fun t => curl (V t)) := by
    obtain ⟨N,hN,hn⟩ := (plane_energy_bounds hv).2
    refine ⟨2*N, by positivity, ?_⟩
    intro t ht
    obtain ⟨hm,he⟩ := curl_size (hv.gradient t ht)
    norm_num [size] at he
    rw [mul_assoc]
    exact ⟨hm,he.trans (mul_le_mul_of_nonneg_left (hn t ht).2 (by norm_num))⟩
  have hg : LpPower 2 (-(1:ℝ)/2) gaussian := by
    simpa [LpPower,size] using gaussian_size
  exact (hg.scale β).add hc (by norm_num)

end ExteriorFlow
