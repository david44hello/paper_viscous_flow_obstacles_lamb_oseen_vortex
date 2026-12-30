-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Continuity of a curve by uniform approximation from earlier times -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem continuous_from_left_orbit {E : Type} [MetricSpace E]
    {f : ℝ → E} {G : ℝ → ℝ → E}
    (hc : ∀ s > 0, ContinuousOn (G s) (Ioi s))
    (h : ∀ a > 0, ∀ b > a, ∃ C : ℝ, ∃ γ : ℝ, 0 < C ∧ 0 < γ ∧
      ∀ s ∈ Icc a b, ∀ r ∈ Ioc s b, dist (f r) (G s r) ≤ C * (r-s)^γ) :
    ContinuousOn f (Ioi 0) := by
  intro t ht
  change 0 < t at ht
  have ha : 0 < t / 2 := by linarith
  have hat : t / 2 < t := by linarith
  have htb : t < 2 * t := by linarith
  obtain ⟨C, γ, hC, hγ, happ⟩ :=
    h (t / 2) ha (2 * t) (by linarith)
  have hpow : Continuous (fun x : ℝ => C * x ^ γ) := by
    exact continuous_const.mul
      (continuous_id.rpow_const (fun _ => Or.inr hγ.le))
  apply ContinuousAt.continuousWithinAt
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hzero : C * (t - t) ^ γ < ε / 4 := by
    rw [sub_self, Real.zero_rpow hγ.ne', mul_zero]
    linarith
  have hsmall : ∀ᶠ s in 𝓝 t, C * (t - s) ^ γ < ε / 4 := by
    have hd : Continuous (fun s : ℝ => t - s) :=
      continuous_const.sub continuous_id
    have hp : ContinuousAt (fun s : ℝ => C * (t - s) ^ γ) t :=
      (hpow.comp hd).continuousAt
    have hev : ∀ᶠ x in 𝓝 (C * (t - t) ^ γ), x < ε / 4 :=
      Iio_mem_nhds hzero
    exact hp.tendsto.eventually hev
  have hnear : ∀ᶠ s in 𝓝 t, t / 2 < s := Ioi_mem_nhds hat
  have hboth : ∀ᶠ s in 𝓝[<] t, t / 2 < s ∧ C * (t - s) ^ γ < ε / 4 :=
    (hnear.and hsmall).filter_mono nhdsWithin_le_nhds
  have hleft : ∀ᶠ s in 𝓝[<] t, s < t := self_mem_nhdsWithin
  obtain ⟨s, ⟨has, hs⟩, hst⟩ := (hboth.and hleft).exists
  have hspos : 0 < s := ha.trans has
  have hsI : s ∈ Icc (t / 2) (2 * t) :=
    ⟨has.le, (hst.trans htb).le⟩
  have hft : dist (f t) (G s t) ≤ C * (t - s) ^ γ :=
    happ s hsI t ⟨hst, htb.le⟩
  rw [dist_comm (f t) (G s t)] at hft
  have hg : ContinuousAt (G s) t :=
    (hc s hspos).continuousAt (Ioi_mem_nhds hst)
  have hGnear : ∀ᶠ r in 𝓝 t, dist (G s r) (G s t) < ε / 4 :=
    Metric.tendsto_nhds.mp hg.tendsto (ε / 4) (by linarith)
  have happrox : ∀ᶠ r in 𝓝 t, C * (r - s) ^ γ < ε / 4 := by
    have hd : Continuous (fun r : ℝ => r - s) :=
      continuous_id.sub continuous_const
    have hp : ContinuousAt (fun r : ℝ => C * (r - s) ^ γ) t :=
      (hpow.comp hd).continuousAt
    have hev : ∀ᶠ x in 𝓝 (C * (t - s) ^ γ), x < ε / 4 :=
      Iio_mem_nhds hs
    exact hp.tendsto.eventually hev
  filter_upwards [Ioo_mem_nhds hst htb, happrox, hGnear] with r hr har hgr
  have hfr : dist (f r) (G s r) ≤ C * (r - s) ^ γ :=
    happ s hsI r ⟨hr.1, hr.2.le⟩
  calc
    dist (f r) (f t)
        ≤ dist (f r) (G s r) + dist (G s r) (f t) :=
          dist_triangle _ _ _
    _ ≤ dist (f r) (G s r) +
          (dist (G s r) (G s t) + dist (G s t) (f t)) :=
          add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by linarith only [hfr, har, hgr, hft, hs, hε]

end ExteriorFlow
