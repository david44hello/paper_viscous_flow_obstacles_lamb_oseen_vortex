-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Weak initial trace by a dense family of tests -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem trace_on_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {V : ℝ → E} {S : Set E} (hd : Dense S) {C : ℝ} (hc : 0 < C)
    (hb : ∀ t > 0, ‖V t‖ ≤ C)
    (hsmall : ∀ x ∈ S, ∃ K : ℝ, ∀ t > 0, |inner ℝ (V t) x| ≤ K * Real.sqrt t) :
    ∀ x : E, Tendsto (fun t => inner ℝ (V t) x) (𝓝[>] 0) (𝓝 0) := by
  intro x
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  obtain ⟨z, hz, hdist⟩ :=
    Metric.mem_closure_iff.mp (hd x) (ε / (2 * C)) (by positivity)
  have hxz : ‖x - z‖ < ε / (2 * C) := by
    simpa only [← dist_eq_norm, dist_comm z x] using hdist
  have hC : C * ‖x - z‖ < ε / 2 := by
    have hmul := (lt_div_iff₀ (show 0 < 2 * C by positivity)).mp hxz
    linarith
  obtain ⟨K, hK⟩ := hsmall z hz
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hs : Tendsto (fun t : ℝ => K * Real.sqrt t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.sqrt_zero, mul_zero] using hsqrt.const_mul K
  filter_upwards [hs.eventually (Iio_mem_nhds (half_pos hε)),
    self_mem_nhdsWithin] with t hKt ht
  change K * Real.sqrt t < ε / 2 at hKt
  change 0 < t at ht
  rw [Real.dist_eq, sub_zero]
  calc
    |inner ℝ (V t) x| =
        |inner ℝ (V t) (x - z) + inner ℝ (V t) z| := by
      rw [inner_sub_right, sub_add_cancel]
    _ ≤ |inner ℝ (V t) (x - z)| + |inner ℝ (V t) z| :=
      abs_add_le _ _
    _ ≤ ‖V t‖ * ‖x - z‖ + K * Real.sqrt t :=
      add_le_add (abs_real_inner_le_norm _ _) (hK t ht)
    _ ≤ C * ‖x - z‖ + K * Real.sqrt t :=
      add_le_add (mul_le_mul_of_nonneg_right (hb t ht) (norm_nonneg _)) le_rfl
    _ < ε / 2 + ε / 2 := add_lt_add hC hKt
    _ = ε := add_halves ε

theorem limiting_pairing {a b d g : ℕ → ℝ} {A G c : ℝ}
    (ha : Tendsto a atTop (𝓝 A)) (hb : Tendsto b atTop (𝓝 0))
    (hd : ∃ D, Tendsto d atTop (𝓝 D)) (hg : Tendsto g atTop (𝓝 G))
    (h : ∀ᶠ k in atTop, |a k| ≤ b k * d k + c * g k) :
    |A| ≤ c * G := by
  obtain ⟨D, hD⟩ := hd
  have hr : Tendsto (fun k => b k * d k + c * g k) atTop (𝓝 (c * G)) := by
    simpa only [zero_mul, zero_add] using (hb.mul hD).add (hg.const_mul c)
  exact le_of_tendsto_of_tendsto ha.abs hr h

end ExteriorFlow
