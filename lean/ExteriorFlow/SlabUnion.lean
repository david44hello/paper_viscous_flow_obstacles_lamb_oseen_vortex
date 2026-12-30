-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Basic

/-! # Almost everywhere statements on all positive times -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem ae_from_positive_slabs {P : ℝ → Prop}
    (hp : ∀ s > 0, ∀ t > s, ∀ᵐ r ∂volume.restrict (Ioo s t), P r) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r := by
  have h : ∀ᵐ r : ℝ ∂volume, ∀ n : ℕ,
      r ∈ Ioo (1 / ((n : ℝ) + 2)) ((n : ℝ) + 2) → P r := by
    rw [ae_all_iff]
    intro n
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hd : 0 < (n : ℝ) + 2 := by linarith
    have hlt : 1 / ((n : ℝ) + 2) < (n : ℝ) + 2 := by
      rw [div_lt_iff₀ hd]
      nlinarith
    exact (ae_restrict_iff' measurableSet_Ioo).mp
      (hp _ (div_pos zero_lt_one hd) _ hlt)
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [h] with r hr
  intro hr0
  change 0 < r at hr0
  obtain ⟨n, hn⟩ := exists_nat_gt (max r (1 / r))
  have hlarge : max r (1 / r) < (n : ℝ) + 2 := by linarith
  obtain ⟨hrt, hinv⟩ := max_lt_iff.mp hlarge
  refine hr n ⟨?_, hrt⟩
  rw [div_lt_iff₀ (show 0 < (n : ℝ) + 2 by positivity), mul_comm]
  exact (div_lt_iff₀ hr0).mp hinv

theorem initial_regular_point {P : ℝ → Prop}
    (hp : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), P r) {s : ℝ} (hs : 0 < s) :
    ∃ r ∈ Ioo 0 s, P r := by
  by_contra h
  have hnull : volume {r : ℝ | ¬ (r ∈ Ioi (0 : ℝ) → P r)} = 0 :=
    ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp hp)
  have hsub : Ioo (0 : ℝ) s ⊆ {r : ℝ | ¬ (r ∈ Ioi (0 : ℝ) → P r)} := by
    intro r hr
    exact fun hP => h ⟨r, hr, hP hr.1⟩
  have hz := measure_mono_null hsub hnull
  rw [Real.volume_Ioo] at hz
  exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hs))) hz

end ExteriorFlow
