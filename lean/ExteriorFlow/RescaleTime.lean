-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.ScaledProfiles

/-! # Parabolic time modulus and compactness of the rescaled velocity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {v : PathField} {K : ℝ}

def TimeControl (Ω : Region) (v : PathField) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ t ≥ 1, ∀ s ≥ t,
    l2dist Ω (v s) (v t) ≤ K * Real.sqrt ((s-t)/t)

private theorem two_sided_time (hf : ∀ t > 0, formSpace Ω (v t))
    (hu : ∀ t ≥ 1, ∀ s ≥ t, l2dist Ω (v s) (v t) ≤ K * Real.sqrt ((s-t)/t))
    {t s : ℝ} (ht : 1 ≤ t) (hs : 1 ≤ s) :
    l2dist Ω (v s) (v t) ≤ K * Real.sqrt (|s-t| / min s t) := by
  rcases le_total t s with hl | hl
  · rw [abs_of_nonneg (sub_nonneg.mpr hl),min_eq_right hl]
    exact hu t ht s hl
  rw [abs_of_nonpos (sub_nonpos.mpr hl),neg_sub,min_eq_left hl]
  have he : l2dist Ω (v s) (v t) = l2dist Ω (v t) (v s) := by
    have hv₁ := (hf s (by linarith)).1.1
    have hv₂ := (hf t (by linarith)).1.1
    rw [l2dist_eq hv₁ hv₂,l2dist_eq hv₂ hv₁,dist_comm]
  rw [he]
  exact hu s hs t hl

private theorem local_delta {t ε : ℝ} (ht : 0 < t) (he : 0 < ε) (K : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, |s-t| < δ →
      t/2 < s ∧ K * Real.sqrt (|s-t| / min s t) ≤ ε := by
  let f := fun s : ℝ => K * Real.sqrt (|s-t| / min s t)
  have hc : ContinuousAt f t := by
    have hn : min t t ≠ 0 := by simpa using ht.ne'
    unfold f
    fun_prop (disch := assumption)
  have hz : f t = 0 := by simp [f]
  obtain ⟨d,hd,h⟩ := Metric.continuousAt_iff.mp hc ε he
  refine ⟨min d (t/2),lt_min hd (by positivity),?_⟩
  intro s hs
  have hl := h (x := s) (by rw [Real.dist_eq]; exact hs.trans_le (min_le_left _ _))
  rw [Real.dist_eq,hz,sub_zero] at hl
  exact ⟨by linarith [neg_le_abs (s-t),hs.trans_le (min_le_right _ _)],
    (le_abs_self _).trans hl.le⟩

theorem controlled_rescalings (ho : IsOpen Ω) (hv : Bounded Ω v)
    (hf : ∀ t > 0, formSpace Ω (v t)) (hu : TimeControl Ω v)
    {T : ℕ → ℝ} (ht : Zoom T) (z : ℕ → Plane) :
    ∃ C, Controlled (fun k => rescaled Ω v (T k) (z k)) C := by
  obtain ⟨K,hK,hN,hD⟩ := hv
  obtain ⟨L,hL,hmod⟩ := hu
  have htend (r : ℝ) (hr : 0 < r) : ∀ᶠ k in atTop, 1 ≤ T k * r := by
    filter_upwards [ht.1.eventually (eventually_ge_atTop (1/r))] with k hk
    exact (div_le_iff₀ hr).mp hk
  have hpos (k : ℕ) : 0 < T k := zero_lt_one.trans_le (ht.2 k)
  refine ⟨K + Real.sqrt K,by positivity,?_,?_⟩
  · intro t h
    filter_upwards [htend t h] with k hk
    exact spatial_bounds ho.measurableSet h (hpos k) hk
      (hf _ (mul_pos (hpos k) h)) _ hK hN hD
  · intro t h ε hε
    obtain ⟨δ,hδ,hne⟩ := local_delta h hε L
    refine ⟨δ,hδ,?_⟩
    filter_upwards [htend (t/2) (by positivity)] with k hk
    intro s hs
    obtain ⟨hs',he⟩ := hne s hs
    have hs0 : 0 < s := by linarith
    have hTk := hpos k
    have hTs := hk.trans (mul_le_mul_of_nonneg_left hs'.le hTk.le)
    have hTt := hk.trans (mul_le_mul_of_nonneg_left (by linarith : t/2 ≤ t) hTk.le)
    have hf₁ := (hf _ (mul_pos hTk hs0)).1
    have hf₂ := (hf _ (mul_pos hTk h)).1
    refine ⟨hs0,(rescaled_space ho.measurableSet hTk hf₁ _).1,?_⟩
    rw [rescaled_distance ho.measurableSet hTk hf₁ hf₂]
    apply (two_sided_time hf hmod hTt hTs).trans
    rw [← mul_sub,abs_mul,abs_of_pos hTk,
      ← mul_min_of_nonneg _ _ hTk.le, mul_div_mul_left _ _ hTk.ne']
    exact he

theorem compactness_of_control (ho : IsOpen Ω) (hv : Bounded Ω v)
    (hf : ∀ t > 0, formSpace Ω (v t)) (hu : TimeControl Ω v)
    (hr : SpatialRellich) : Compactness Ω v := by
  intro T ht z
  obtain ⟨_,h⟩ := controlled_rescalings ho hv hf hu ht z
  exact extract_limit hr h

end ExteriorFlow
