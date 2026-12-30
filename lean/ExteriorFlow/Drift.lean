-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Bounds
public import ExteriorFlow.Averages
public import ExteriorFlow.AveragingEstimate

/-! # Controlling the logarithm of the running energy by dissipation -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem tune {B C : ℝ} (hB : 0 < B) (hC : 0 < C) :
    ∃ b ρ M : ℝ, 0 < b ∧ b ≤ 1/8 ∧ 3*b*C ≤ 1/4 ∧ 0 < ρ ∧ ρ ≤ 1 ∧
      B * ρ^2 ≤ b ∧ 0 < M ∧ 8*B ≤ M ∧ 1 ≤ M * (b * ρ^2) := by
  let b := min (1/8 : ℝ) (1/(12*C))
  have hb : 0 < b := by unfold b; positivity
  have hbc := (le_div_iff₀ (by positivity : 0 < 12*C)).mp
    (show b ≤ 1/(12*C) from min_le_right _ _)
  let ρ := Real.sqrt (min 1 (b/B))
  have hr : 0 < ρ := by unfold ρ; positivity
  have hrs : ρ^2 = min 1 (b/B) := Real.sq_sqrt (by positivity)
  have h1 : ρ^2 ≤ 1 := hrs.le.trans (min_le_left _ _)
  have h2 : ρ^2 ≤ b/B := hrs.le.trans (min_le_right _ _)
  let M := max (8*B) (1 / (b * ρ^2))
  refine ⟨b, ρ, M, hb, min_le_left _ _, by linarith, hr, by nlinarith, ?_,
    by unfold M; positivity, le_max_left _ _, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hB).mp h2
  · exact (div_le_iff₀ (by positivity : 0 < b * ρ^2)).mp (le_max_right _ _)

/-- Avoid estimating the measure of the exceptional set. The factor in front
of the dissipation is chosen before the threshold on the running energy. -/
private theorem ratio_estimate {b ρ M B n D m h : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1/8) (hr : 0 < ρ) (hB : B * ρ^2 ≤ b)
    (hM : 0 < M) (hbM : 8*B ≤ M) (hrM : 1 ≤ M * (b * ρ^2))
    (hD : 0 ≤ D) (hm : M ≤ m) (hh : 0 ≤ h)
    (hn : n ≤ D / ρ^2 + B + B * ρ^2 * m * (1 + h)) :
    n / m ≤ 1/4 + b * (D + h) := by
  have hm0 := hM.trans_le hm
  have he : D / ρ^2 ≤ b * D * m := by
    rw [div_le_iff₀ (sq_pos_of_pos hr)]
    calc
      D = D * 1 := (mul_one D).symm
      _ ≤ D * (m * (b * ρ^2)) :=
        mul_le_mul_of_nonneg_left (hrM.trans
          (mul_le_mul_of_nonneg_right hm (by positivity))) hD
      _ = _ := by ring
  have hu := mul_le_mul_of_nonneg_right hB
    (show 0 ≤ m * (1 + h) by positivity)
  rw [div_le_iff₀ hm0]
  linarith only [hn, he, hu, hbM, hm, mul_le_mul_of_nonneg_right hb' hm0.le]

private theorem drift_point {b m n r y h : ℝ}
    (hr : 0 < r) (hm : 0 < m)
    (hbound : n / m ≤ 1/4 + b * ((1+r)*y + h)) :
    ((n - m / 2) / (1 + r)) / m + 2*b * (y - h / (2*(1+r))) ≤
      3*b*y - 1 / (4*(1+r)) := by
  have hr1 : 0 < 1+r := by positivity
  calc
    _ = (n / m - 1/2 - b*h) / (1+r) + 2*b*y := by field_simp; ring
    _ ≤ (1/4 + b*((1+r)*y+h) - 1/2 - b*h) / (1+r) + 2*b*y := by
      gcongr
    _ = _ := by field_simp; ring

theorem choose_drift {n y : ℝ → ℝ} {B C : ℝ} (hB : 0 < B) (hC : 0 < C)
    (hp : Profiles n y) (hsplit : SplitBound n y B) :
    ∃ b M : ℝ, 0 < b ∧ 3*b*C ≤ 1/4 ∧ 0 < M ∧
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → (∀ r ∈ Icc s t, M ≤ past n r) →
        (∀ᵐ r ∂volume.restrict (Ioo s t),
          deriv (past n) r / past n r + 2 * b * deriv (diss y) r ≤
            3 * b * y r - 1 / (4 * (1 + r))) := by
  obtain ⟨b,ρ,M,hb,hb',hbc,hr,hr',hBr,hM,hBM,hrM⟩ := tune hB hC
  refine ⟨b,M,hb,hbc,hM,?_⟩
  intro s t hs hst hmass
  have ht := hs.trans hst
  have ha := (averages_ac ht (hp.continuous.mono Icc_subset_Ici_self)
    (hp.locally_integrable t ht)).2.2
  have hsub : volume.restrict (Ioo s t) ≤ volume.restrict (Ioo (0 : ℝ) t) :=
    Measure.restrict_mono (Ioo_subset_Ioo hs le_rfl) le_rfl
  filter_upwards [ae_mono hsub ha, ae_restrict_mem measurableSet_Ioo] with r hd hrt
  have hpos := hs.trans_lt hrt.1
  have hm := hmass r ⟨hrt.1.le, hrt.2.le⟩
  have hh := (averages_nonneg hpos.le hp.nonneg hp.grad_nonneg).2
  rw [hd.1.deriv, hd.2.deriv]
  exact drift_point hpos (hM.trans_le hm)
    (ratio_estimate hb hb' hr hBr hM hBM hrM
      (mul_nonneg (by positivity) (hp.grad_nonneg r hpos.le)) hm hh
      (hsplit r hpos ρ hr hr'))

end ExteriorFlow
