-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Extending convergence on smooth functions by a uniform L1 bound -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem scalarTest_abs_bound {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    ∃ M : ℝ, ∀ x, |φ x| ≤ M := by
  have hk : IsCompact (tsupport φ) := hφ.2.1
  obtain ⟨M, hM⟩ := (hk.image hφ.1.continuous.abs).bddAbove
  refine ⟨|M|, fun x => ?_⟩
  by_cases hx : φ x = 0
  · rw [hx, abs_zero]
    exact abs_nonneg _
  · have hxt : x ∈ tsupport φ :=
      subset_closure (show x ∈ Function.support φ from hx)
    have hle : |φ x| ≤ M := hM ⟨x, hxt, rfl⟩
    exact hle.trans (le_abs_self M)

theorem integrable_mul_of_abs_bound {w g : Plane → ℝ} {B : ℝ}
    (hw : Integrable w volume) (hg : Continuous g)
    (hB : ∀ x, |g x| ≤ B) :
    Integrable (fun x => w x * g x) volume := by
  refine (hw.abs.mul_const B).mono'
    (hw.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)

private theorem abs_integral_mul_bound {w g : Plane → ℝ} {B C : ℝ}
    (hw : Integrable w volume)
    (hprod : Integrable (fun x => w x * g x) volume)
    (hB : ∀ x, |g x| ≤ B) (hB0 : 0 ≤ B)
    (hC : (∫ x, |w x|) ≤ C) :
    |∫ x, w x * g x| ≤ C * B := by
  calc
    |∫ x, w x * g x| ≤ ∫ x, |w x * g x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume) (fun x => w x * g x))
    _ ≤ ∫ x, |w x| * B := by
      apply integral_mono hprod.abs (hw.abs.mul_const B)
      intro x
      change |w x * g x| ≤ |w x| * B
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
    _ = (∫ x, |w x|) * B := by rw [integral_mul_const]
    _ ≤ C * B := mul_le_mul_of_nonneg_right hC hB0

theorem extend_trace {α : ℝ} {W : ℝ → Plane → ℝ} {C : ℝ}
    (hc : 0 < C) (hi : ∀ t > 0, Integrable (W t) volume)
    (hb : ∀ t > 0, (∫ x, |W t x|) ≤ C)
    (hs : ∀ φ, scalarTest univ φ →
      Tendsto (fun t => ∫ x, W t x * φ x) (𝓝[>] 0) (𝓝 (α * φ 0)))
    (f : Plane → ℝ) (hf : Continuous f)
    (hd : ∀ ε : ℝ, 0 < ε → ∃ φ, scalarTest univ φ ∧ ∀ x, |f x - φ x| ≤ ε) :
    Tendsto (fun t => ∫ x, W t x * f x) (𝓝[>] 0) (𝓝 (α * f 0)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε / (1 + |α| + C)
  have hden : 0 < 1 + |α| + C := by positivity
  have hδ : 0 < δ := div_pos hε hden
  have htotal : C * δ + δ + |α| * δ = ε := by
    calc
      C * δ + δ + |α| * δ = δ * (1 + |α| + C) := by ring
      _ = ε := div_mul_cancel₀ ε hden.ne'
  obtain ⟨φ, hφ, hclose⟩ := hd δ hδ
  obtain ⟨M, hM⟩ := scalarTest_abs_bound hφ
  have hφc : Continuous φ := hφ.1.continuous
  have horigin : |α * (f 0 - φ 0)| ≤ |α| * δ := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hclose 0) (abs_nonneg _)
  have hlim := (Metric.tendsto_nhds.mp (hs φ hφ)) δ hδ
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 < t :=
    self_mem_nhdsWithin
  filter_upwards [hpos, hlim] with t ht htφ
  have hw := hi t ht
  have hφint : Integrable (fun x => W t x * φ x) volume :=
    integrable_mul_of_abs_bound hw hφc hM
  have herrint : Integrable (fun x => W t x * (f x - φ x)) volume :=
    integrable_mul_of_abs_bound hw (hf.sub hφc) hclose
  have herr : |∫ x, W t x * (f x - φ x)| ≤ C * δ :=
    abs_integral_mul_bound hw herrint hclose hδ.le (hb t ht)
  have hsplit :
      (∫ x, W t x * f x) =
        (∫ x, W t x * (f x - φ x)) + (∫ x, W t x * φ x) := by
    rw [← integral_add herrint hφint]
    simp only [mul_sub, sub_add_cancel]
  change dist (∫ x, W t x * φ x) (α * φ 0) < δ at htφ
  change dist (∫ x, W t x * f x) (α * f 0) < ε
  rw [Real.dist_eq] at htφ ⊢
  rw [hsplit]
  rw [mul_sub] at horigin
  have he := abs_le.mp herr
  have hm := abs_lt.mp htφ
  have ha := abs_le.mp horigin
  apply abs_lt.mpr
  constructor <;>
    linarith only [he.1, he.2, hm.1, hm.2, ha.1, ha.2, htotal]

end ExteriorFlow
