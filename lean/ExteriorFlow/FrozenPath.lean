-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Stationary
public import ExteriorFlow.ScalarForm
public import ExteriorFlow.ScalarDiff
public import ExteriorFlow.TemporalBounds
public import ExteriorFlow.FrozenForm
public import ExteriorFlow.FrozenContinuity

/-! # Energy-class admissibility of the background frozen at any nonnegative time -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A T s : ℝ} {v₀ : Field} {v : PathField}

theorem truncated_difference_form (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hT : 0 ≤ T) (hs : 0 ≤ s) :
    formSpace Ω (truncated χ T - truncated χ s) := by
  have ht := smooth_truncated hχ hT
  have hu := smooth_truncated hχ hs
  apply background_form ho hχ hT hs
  · rcases le_total T s with h | h
    · exact (ha.difference s hs T ⟨hT,h⟩).1
    · simpa only [neg_sub] using (ha.difference T hT s ⟨hs,h⟩).1.neg
  · rw [jac_sub ht hu]
    exact (ha.gradient T hT).1.sub (ha.gradient s hs).1
  · exact smooth_solenoidal_sub ht.continuous hu.continuous (hb T hT).1 (hb s hs).1

theorem frozen_path (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hT : 0 ≤ T) (hv : Solution Ω χ α v₀ v) :
    EnergyPath Ω (frozen χ α v T) := by
  have he (r : ℝ) : frozen χ α v T r = v r - α • (truncated χ T - truncated χ r) := by
    unfold frozen velocity
    rw [smul_sub]
    abel
  have hd (r : ℝ) (hr : 0 ≤ r) :=
    scalar_form (c := α) ho (truncated_difference_form ho hχ ha hb hT hr)
  have hf : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), formSpace Ω (frozen χ α v T r) := by
    filter_upwards [hv.noSlip,ae_restrict_mem measurableSet_Ioi] with r h hr
    rw [he]
    exact (form_space_sub ho h.1 (hd r (le_of_lt hr))).1
  refine ⟨?_,continuous_frozen hT hv ha,hf,?_⟩
  · intro r hr
    rw [he]
    exact energy_space_sub (hv.finite r hr) (hd r hr).1
  · have hbg := background_square (α := α) hT ha
    apply time_control_congr (square_control_sub (velocity_square ho hχ ha hv) hbg)
    filter_upwards [hf] with r hr
    have hid : α • truncated χ T + frozen χ α v T r = velocity χ α v r := by
      unfold frozen
      abel
    have hg := grad_velocity ho hχ ha α hT hr
    rw [hid] at hg
    filter_upwards [hg] with x hx
    simp only [Pi.sub_apply,Pi.add_apply] at hx ⊢
    rw [hx, add_sub_cancel_left]

theorem frozen_identity (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hb : StationaryBackground Ω χ)
    (hl : Ladyzhenskaya Ω) (hp : TransportByParts Ω) (hr : EnergyRule Ω)
    (hv : Solution Ω χ α v₀ v) : FrozenIdentity Ω χ α v := by
  intro t ht
  obtain ⟨hf,hd⟩ := velocity_forcing ho hχ ha hl hv
  have hc := frozen_path ho hχ ha hb ht hv
  have hconst := constant_driven Ω (α • truncated χ t)
  have h₀ := driven_difference hd hconst hf (constant_zero_control Ω)
    (velocity_test_integrable hχ hv.finite)
    (fun φ hφ _ _ => background_test_integrable α hχ φ hφ t ht)
  rw [sub_zero] at h₀
  obtain ⟨hi,hac,hid⟩ := hr _ _ hc hf h₀ t ht
  refine ⟨hac,hi,?_⟩
  have hsub : volume.restrict (Ioo 0 t) ≤ volume.restrict (Ioi (0:ℝ)) :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  filter_upwards [hid,hc.admissible.filter_mono (ae_mono hsub),
    ae_restrict_mem measurableSet_Ioo] with r he hX hrt
  have hsol := hv.equation.1 r hrt.1.le
  have hp' := frozen_stress ho hχ ha hp hb hl ht hsol hX
  rw [hp'] at he
  exact eq_sub_iff_add_eq.mp he

end ExteriorFlow
