-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Gradient decay from energy decay and a local derivative bound -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private lemma exists_small_point {v y z : ℝ → ℝ} {C t a k : ℝ}
    (ht : 0 < t) (ha : 3*t/4 ≤ a) (hat : a < t)
    (hint : IntervalIntegrable z volume (3*t/4) t)
    (hz : ∀ r ≥ 0, 0 ≤ z r)
    (hbound : t * (∫ r in 3*t/4..t, z r) ≤ C)
    (hpair : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), y r ^ 2 ≤ v r ^ 2 * z r)
    (hk : C < t * ((t - a) * k)) :
    ∃ s ∈ Ioc a t, y s ^ 2 ≤ v s ^ 2 * z s ∧ z s ≤ k := by
  have hbase : 0 ≤ 3*t/4 := by positivity
  have ha0 : 0 ≤ a := hbase.trans ha
  have hpieces : ∀ u w : ℝ, 3*t/4 ≤ u → u ≤ w → w ≤ t →
      IntervalIntegrable z volume u w := by
    intro u w hu huw hw
    constructor
    · apply hint.1.mono_set
      intro r hr
      exact ⟨hu.trans_lt hr.1, hr.2.trans hw⟩
    · apply hint.2.mono_set
      intro r hr
      exact ((not_lt_of_ge (hr.2.trans huw)) hr.1).elim
  have hleft := hpieces (3*t/4) a le_rfl ha hat.le
  have hright := hpieces a t ha hat.le le_rfl
  have hpos : 0 ≤ ∫ r in 3*t/4..a, z r := by
    apply intervalIntegral.integral_nonneg ha
    intro r hr
    exact hz r (hbase.trans hr.1)
  by_contra hnone
  have hle : ∀ᵐ r ∂volume.restrict (Ioc a t), k ≤ z r := by
    rw [ae_restrict_iff' measurableSet_Ioi] at hpair
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hpair] with r hr
    intro hmem
    exact le_of_not_gt fun hlt =>
      hnone ⟨r, hmem, hr (ha0.trans_lt hmem.1), hlt.le⟩
  have hcomp : (∫ _ in a..t, k) ≤ ∫ r in a..t, z r := by
    rw [intervalIntegral.integral_of_le hat.le,
      intervalIntegral.integral_of_le hat.le]
    have hconst : IntervalIntegrable (fun _ : ℝ => k) volume a t :=
      intervalIntegrable_const
    exact integral_mono_ae hconst.1 hright.1 hle
  rw [intervalIntegral.integral_const, smul_eq_mul] at hcomp
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft hright] at hbound
  apply (not_le_of_gt hk)
  refine le_trans ?_ hbound
  exact mul_le_mul_of_nonneg_left
    (hcomp.trans (le_add_of_nonneg_left hpos)) ht.le

theorem gradient_tendsto {v y z : ℝ → ℝ} {C : ℝ}
    (hc : 0 < C) (hv : Tendsto v atTop (𝓝 0)) (hy : ∀ t ≥ 2, 0 ≤ y t)
    (hz : ∀ r ≥ 0, 0 ≤ z r)
    (hint : ∀ t ≥ 2, IntervalIntegrable z volume (3*t/4) t)
    (hbound : ∀ t ≥ 2, t * (∫ r in 3*t/4..t, z r) ≤ C)
    (hpair : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), y r ^ 2 ≤ v r ^ 2 * z r)
    (hinc : ∀ t ≥ 2, ∀ s ∈ Icc (3*t/4) t, y t ≤ y s + C * (t-s) / t^2) :
    Tendsto (fun t => t * y t) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let θ : ℝ := min (1/4) (ε / (4*C))
  have hθ : 0 < θ := by
    dsimp [θ]
    exact lt_min (by norm_num) (by positivity)
  have hθq : θ ≤ 1/4 := min_le_left _ _
  have hθC : θ * (4*C) ≤ ε := by
    apply (le_div_iff₀ (by positivity : 0 < 4*C)).mp
    exact min_le_right _ _
  have hlim : Tendsto (fun s => v s ^ 2 * (2*C)) atTop
      (𝓝 ((0 : ℝ) ^ 2 * (2*C))) :=
    (hv.pow 2).mul tendsto_const_nhds
  have hzero : (0 : ℝ) ^ 2 * (2*C) < θ * (ε/2)^2 := by
    rw [zero_pow (by decide : 2 ≠ 0), zero_mul]
    positivity
  have hneigh : ∀ᶠ x in 𝓝 ((0 : ℝ) ^ 2 * (2*C)),
      x < θ * (ε/2)^2 :=
    Iio_mem_nhds hzero
  have hsmall : ∀ᶠ s in atTop, v s ^ 2 * (2*C) < θ * (ε/2)^2 :=
    hlim.eventually hneigh
  obtain ⟨T, hT⟩ := eventually_atTop.1 hsmall
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_ge_atTop (2*T)] with t ht htT
  have ht0 : 0 < t := by linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht0.le (hy t ht))]
  let a : ℝ := (1-θ)*t
  have hlow : 3*t/4 ≤ a := by
    dsimp [a]
    nlinarith only [mul_le_mul_of_nonneg_right hθq ht0.le]
  have hgap : t - a = θ*t := by
    dsimp [a]
    ring
  have hat : a < t := by
    linarith only [hgap, mul_pos hθ ht0]
  have hden : 0 < θ*t^2 := by positivity
  have hk : C < t * ((t-a) * (2*C / (θ*t^2))) := by
    rw [hgap]
    calc
      C < 2*C := by linarith
      _ = t * (θ*t * (2*C / (θ*t^2))) := by
        field_simp
  obtain ⟨s, hs, hp, hzs⟩ :=
    exists_small_point ht0 hlow hat (hint t ht) hz (hbound t ht) hpair hk
  have hTs : T ≤ s := by
    linarith only [htT, ht, hlow, hs.1]
  have hzs' : z s * (θ*t^2) ≤ 2*C :=
    (le_div_iff₀ hden).mp hzs
  have hsq : θ * (t * y s)^2 < θ * (ε/2)^2 := by
    calc
      θ * (t * y s)^2 = (θ*t^2) * y s ^ 2 := by ring
      _ ≤ (θ*t^2) * (v s ^ 2 * z s) :=
        mul_le_mul_of_nonneg_left hp hden.le
      _ = v s ^ 2 * (z s * (θ*t^2)) := by ring
      _ ≤ v s ^ 2 * (2*C) :=
        mul_le_mul_of_nonneg_left hzs' (sq_nonneg (v s))
      _ < θ * (ε/2)^2 := hT s hTs
  have hys : t * y s < ε/2 := by
    by_contra! hge
    have hsq' : (ε/2)^2 ≤ (t * y s)^2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    exact (not_le_of_gt hsq) (mul_le_mul_of_nonneg_left hsq' hθ.le)
  have herr : t * (C * (t-s) / t^2) ≤ ε/2 := by
    calc
      t * (C * (t-s) / t^2) ≤ t * (C * (t-a) / t^2) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (sub_le_sub_left hs.1.le t) hc.le)
            (sq_nonneg t)) ht0.le
      _ = θ*C := by
        rw [hgap]
        field_simp
      _ ≤ ε/2 := by nlinarith only [hθC, hε]
  have hscc : s ∈ Icc (3*t/4) t := ⟨hlow.trans hs.1.le, hs.2⟩
  calc
    t * y t ≤ t * (y s + C * (t-s) / t^2) :=
      mul_le_mul_of_nonneg_left (hinc t ht s hscc) ht0.le
    _ < ε := by
      rw [mul_add]
      linarith only [hys, herr]

end ExteriorFlow
