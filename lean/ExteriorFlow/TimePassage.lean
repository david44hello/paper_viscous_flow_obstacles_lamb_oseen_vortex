-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Limit of weak identities under bounded positive-time convergence -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem weak_time_pass {s t : ℝ} (hst : s ≤ t) {f : ℕ → ℝ → ℝ}
    {g : ℝ → ℝ} {a b : ℕ → ℝ} {A B C : ℝ}
    (he : ∀ᶠ k in atTop, IntervalIntegrable (f k) volume s t ∧
      b k - a k = ∫ r in s..t, f k r)
    (hb : ∀ᶠ k in atTop, ∀ r ∈ Icc s t, |f k r| ≤ C)
    (hp : ∀ r ∈ Icc s t, Tendsto (fun k => f k r) atTop (𝓝 (g r)))
    (ha : Tendsto a atTop (𝓝 A)) (hB : Tendsto b atTop (𝓝 B)) :
    IntervalIntegrable g volume s t ∧ B - A = ∫ r in s..t, g r := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (he.and hb)
  let F : ℕ → ℝ → ℝ := fun n => f (n + N)
  have hshift : Tendsto (fun n : ℕ => n + N) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_right n N) tendsto_id
  have hseq (n : ℕ) : IntervalIntegrable (F n) volume s t ∧
      b (n + N) - a (n + N) = ∫ r in s..t, F n r :=
    (hN (n + N) (Nat.le_add_left N n)).1
  have hbound (n : ℕ) (r : ℝ) (hr : r ∈ Icc s t) : ‖F n r‖ ≤ C := by
    rw [Real.norm_eq_abs]
    exact (hN (n + N) (Nat.le_add_left N n)).2 r hr
  have hmem : ∀ᵐ r ∂volume.restrict (Ioc s t), r ∈ Icc s t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact ⟨hr.1.le, hr.2⟩
  have hFm (n : ℕ) :
      AEStronglyMeasurable (F n) (volume.restrict (Ioc s t)) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
      (hseq n).1).aestronglyMeasurable
  have hlim : ∀ᵐ r ∂volume.restrict (Ioc s t),
      Tendsto (fun n => F n r) atTop (𝓝 (g r)) := by
    filter_upwards [hmem] with r hr
    exact (hp r hr).comp hshift
  have hC : Integrable (fun _ : ℝ => C) (volume.restrict (Ioc s t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp intervalIntegrable_const
  have hgm : AEStronglyMeasurable g (volume.restrict (Ioc s t)) := by
    exact aestronglyMeasurable_of_tendsto_ae atTop hFm hlim
  have hgi : Integrable g (volume.restrict (Ioc s t)) := by
    refine hC.mono' hgm ?_
    filter_upwards [hmem, hlim] with r hr hrlim
    exact le_of_tendsto hrlim.norm (Eventually.of_forall fun n => hbound n r hr)
  have hInt : Tendsto (fun n => ∫ r in Ioc s t, F n r)
      atTop (𝓝 (∫ r in Ioc s t, g r)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ : ℝ => C)
      hFm hC ?_ hlim
    intro n
    filter_upwards [hmem] with r hr
    exact hbound n r hr
  have hDiff : Tendsto (fun n => ∫ r in Ioc s t, F n r)
      atTop (𝓝 (B - A)) := by
    apply ((hB.sub ha).comp hshift).congr'
    refine Eventually.of_forall fun n => ?_
    change b (n + N) - a (n + N) = ∫ r in Ioc s t, F n r
    simpa only [intervalIntegral.integral_of_le hst] using (hseq n).2
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr hgi, ?_⟩
  rw [intervalIntegral.integral_of_le hst]
  exact tendsto_nhds_unique hDiff hInt

end ExteriorFlow
