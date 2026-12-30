-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Drift
public import ExteriorFlow.LastCrossing

/-! # Uniform energy from the two-time estimate and the spectral split -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem average_estimate {n y : ℝ → ℝ} {C : ℝ} (hp : Profiles n y)
    (hc : 0 < C) (he : EnergyBudget n y C) (t : ℝ) (ht : 0 ≤ t) :
    n t + diss y t ≤ C * (3 + n 0 + past n t / 2) := by
  have hw : 1 ≤ weight t := by
    simpa [weight] using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1+t by linarith)
  exact (energy_to_average ht hc.le (hp.continuous.mono Icc_subset_Ici_self)
    (hp.locally_integrable t ht) (he t ht)).trans
      (mul_le_mul_of_nonneg_left (by linarith [div_le_self (hp.nonneg 0 le_rfl) hw]) hc.le)

private theorem excursion_bound {n y : ℝ → ℝ} {C b M s t : ℝ} (hp : Profiles n y)
    (hc : 0 < C) (he : EnergyBudget n y C) (hb : 0 < b) (hbc : 3*b*C ≤ 1/4)
    (hM : 0 < M) (hs : 0 ≤ s) (hst : s ≤ t)
    (heq : past n s = M) (hm : ∀ r ∈ Icc s t, M ≤ past n r)
    (hd : ∀ᵐ r ∂volume.restrict (Ioo s t),
      deriv (past n) r / past n r + 2*b * deriv (diss y) r ≤
        3*b * y r - 1 / (4 * (1 + r))) :
    Real.log (past n t) ≤ Real.log M +
      2*b * (C * (3 + n 0 + M/2)) + 3*b*C * (C * (3 + n 0 + M/2) + 1) := by
  have ht := hs.trans hst
  have hint := hp.locally_integrable t ht
  obtain ⟨ha,ha',_⟩ := averages_ac ht (hp.continuous.mono Icc_subset_Ici_self) hint
  have hsub : uIcc s t ⊆ uIcc 0 t := by
    rw [uIcc_of_le hst, uIcc_of_le ht]
    exact Icc_subset_Icc hs le_rfl
  have hlog := log_dissipation hs hst (ha.mono hsub) (ha'.mono hsub)
    (fun r h => hM.trans_le (hm r h)) (hint.mono_set hsub) hd
  rw [heq] at hlog
  have hav := average_estimate hp hc he s hs
  rw [heq] at hav
  have hds := (averages_nonneg hs hp.nonneg hp.grad_nonneg).2
  have hdt := (averages_nonneg ht hp.nonneg hp.grad_nonneg).2
  have hsn := hp.nonneg s hs
  have htn := hp.nonneg t ht
  have he' := mul_le_mul_of_nonneg_left (he t ht s ⟨hs,hst⟩)
    (show 0 ≤ 3*b by positivity)
  have hgap : 0 ≤ Real.log (1+t) - Real.log (1+s) :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))
  have hsmall := mul_le_mul_of_nonneg_right hbc hgap
  have h1 := mul_le_mul_of_nonneg_left
    (show diss y s ≤ C * (3 + n 0 + M/2) by linarith) (show 0 ≤ 2*b by positivity)
  have h2 := mul_le_mul_of_nonneg_left
    (show n s ≤ C * (3 + n 0 + M/2) by linarith) (show 0 ≤ 3*b*C by positivity)
  linarith only [hlog, he', hsmall, h1, h2, mul_nonneg hb.le hdt, mul_nonneg hb.le htn]

/-- Proposition 3.1, the real-variable argument. The two estimates are stated
in physical time. No a priori uniform bound on either average is required. -/
theorem uniform_energy_of_split {n y : ℝ → ℝ} {B C : ℝ}
    (hp : Profiles n y) (hc : 0 < C) (he : EnergyBudget n y C)
    (hB : 0 < B) (hsplit : SplitBound n y B) : UniformEnergy n := by
  obtain ⟨b,M,hb,hbc,hM,hd⟩ := choose_drift hB hc hp hsplit
  let Q := C * (3 + n 0 + M/2)
  let L := Real.log M + 2*b * Q + 3*b*C * (Q + 1)
  let R := max M (Real.exp L)
  have hn := hp.nonneg 0 le_rfl
  have hR : 0 < R := hM.trans_le (le_max_left _ _)
  refine ⟨C * (3 + n 0 + R/2), by positivity, ?_⟩
  intro t ht
  have hm : past n t ≤ R := by
    by_cases h : past n t ≤ M
    · exact h.trans (le_max_left _ _)
    have hmt := lt_of_not_ge h
    have hac := (averages_ac ht (hp.continuous.mono Icc_subset_Ici_self)
      (hp.locally_integrable t ht)).1
    have hcont : ContinuousOn (past n) (Icc 0 t) := by
      simpa only [uIcc_of_le ht] using hac.continuousOn
    have hz : past n 0 < M := by simpa [past] using hM
    obtain ⟨s,hs,heq,hm⟩ := last_crossing ht hcont hz hmt
    have hl : Real.log (past n t) ≤ L := excursion_bound hp hc he hb hbc hM
      hs.1 hs.2.le heq hm (hd s t hs.1 hs.2.le hm)
    exact ((Real.log_le_iff_le_exp (hM.trans hmt)).mp hl).trans (le_max_right _ _)
  have hdt := (averages_nonneg ht hp.nonneg hp.grad_nonneg).2
  exact (le_add_of_nonneg_right hdt).trans ((average_estimate hp hc he t ht).trans
    (mul_le_mul_of_nonneg_left (by linarith) hc.le))

end ExteriorFlow
