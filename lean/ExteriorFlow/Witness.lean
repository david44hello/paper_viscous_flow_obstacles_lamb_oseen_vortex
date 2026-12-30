-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Disk

/-! # Energy solution at rest and a nonzero vortex outside the disk -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem zero_energySpace (Ω : Region) : energySpace Ω 0 := by
  refine ⟨MemLp.zero, ?_⟩
  intro φ _
  simp

private theorem weakJac_zero_of_ae {Ω : Region} {G : Plane → Matrix2}
    (hG : G =ᵐ[volume.restrict Ω] 0) : weakJac Ω 0 G := by
  have hz : MemLp (0 : Plane → Matrix2) 2 (volume.restrict Ω) := MemLp.zero
  have hm : MemLp G 2 (volume.restrict Ω) := by
    refine hz.of_le (hz.aestronglyMeasurable.congr hG.symm) ?_
    filter_upwards [hG] with x hx
    simp [hx]
  refine ⟨hm, ?_⟩
  intro φ _ i j
  have hi : (∫ x in Ω, G x (i,j) * φ x) = ∫ _x in Ω, (0 : ℝ) := by
    apply integral_congr_ae
    filter_upwards [hG] with x hx
    simp [hx]
  rw [hi]
  simp

private theorem zero_weakJac (Ω : Region) : weakJac Ω 0 0 :=
  weakJac_zero_of_ae EventuallyEq.rfl

theorem grad_zero_ae_open {Ω : Region} (ho : IsOpen Ω) :
    grad Ω 0 =ᵐ[volume.restrict Ω] 0 :=
  weakJac_unique ho (grad_of_exists ⟨0, zero_weakJac Ω⟩) (zero_weakJac Ω)

private theorem indicator_grad_zero_ae {Ω : Region}
    (hg : grad Ω 0 =ᵐ[volume.restrict Ω] 0) :
    Ω.indicator (grad Ω 0) =ᵐ[volume] 0 := by
  let bad : Region := {x | grad Ω 0 x ≠ 0}
  have hb : volume.restrict Ω bad = 0 := hg
  have hn : volume (toMeasurable (volume.restrict Ω) bad ∩ Ω) = 0 := by
    rw [← Measure.restrict_apply (measurableSet_toMeasurable _ _),
      measure_toMeasurable, hb]
  change volume {x | Ω.indicator (grad Ω 0) x ≠ 0} = 0
  refine measure_mono_null ?_ hn
  intro x hx
  change Ω.indicator (grad Ω 0) x ≠ 0 at hx
  by_cases h : x ∈ Ω
  · rw [indicator_of_mem h] at hx
    exact ⟨subset_toMeasurable (volume.restrict Ω) bad hx, h⟩
  · exact (hx (indicator_of_notMem h _)).elim

private theorem zero_formSpace_of_grad_ae {Ω : Region}
    (hg : grad Ω 0 =ᵐ[volume.restrict Ω] 0) :
    formSpace Ω 0 := by
  refine ⟨zero_energySpace Ω, ⟨0, zero_weakJac Ω⟩, ?_⟩
  have hz : Ω.indicator (0 : Field) = 0 := by
    funext x
    by_cases hx : x ∈ Ω <;> simp [hx]
  rw [hz]
  exact weakJac_zero_of_ae (ae_restrict_of_ae (indicator_grad_zero_ae hg))

private theorem zero_weakNS_of_grad_ae {Ω : Region}
    (hg : grad Ω 0 =ᵐ[volume.restrict Ω] 0) :
    weakNS Ω 0 (Ici 0) := by
  refine ⟨fun _ _ => (zero_energySpace Ω).2, ?_⟩
  intro φ _ s _ t _ _
  have ht : tensor (0 : Plane) 0 = 0 := by
    ext ij
    simp [tensor]
  have htens :
      dotIntegral Ω (fun _ : Plane => tensor 0 0) (jac φ) = 0 := by
    simp [dotIntegral, ht]
  have hd : dotIntegral Ω (grad Ω 0) (jac φ) = 0 := by
    unfold dotIntegral
    calc
      _ = ∫ _x in Ω, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hg] with x hx
        simp [hx]
      _ = 0 := by simp
  simp only [Pi.zero_apply, htens, hd, sub_self]
  exact ⟨intervalIntegrable_const, by simp⟩

private theorem zero_solution_of_grad_ae {Ω : Region} (χ : Plane → ℝ)
    (hg : grad Ω 0 =ᵐ[volume.restrict Ω] 0) :
    Solution Ω χ 0 0 0 := by
  have hv : velocity χ 0 0 = 0 := by
    funext t
    simp [velocity]
  refine ⟨EventuallyEq.rfl, fun _ _ => zero_energySpace Ω,
    ?_, ?_, ?_, ?_⟩
  · change ContinuousOn (fun _ : ℝ => inL2 Ω (0 : Field)) (Ici 0)
    exact continuousOn_const
  · rw [hv]
    exact Eventually.of_forall fun _ =>
      ⟨zero_formSpace_of_grad_ae hg, ⟨0, zero_weakJac Ω⟩⟩
  · intro T _
    let : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) T)) :=
      ⟨by
        rw [Measure.restrict_apply_univ]
        exact isCompact_Icc.measure_lt_top⟩
    change MemLp (fun _ : ℝ => inL2 Ω (grad Ω 0)) 2
      (volume.restrict (Icc 0 T))
    exact memLp_const (inL2 Ω (grad Ω 0))
  · rw [hv]
    exact zero_weakNS_of_grad_ae hg

theorem zero_solution_open {Ω : Region} (hΩ : IsOpen Ω)
    (χ : Plane → ℝ) : Solution Ω χ 0 0 0 :=
  zero_solution_of_grad_ae χ (grad_zero_ae_open hΩ)

theorem truncated_nonzero {Ω : Region} {χ : Plane → ℝ} (hχ : Cutoff Ω χ)
    {α : ℝ} (ha : α ≠ 0) :
    ∃ x ∈ Ω, velocity χ α 0 0 x ≠ 0 := by
  obtain ⟨R, hR, hball, _, hone⟩ := hχ.radii
  let x : Plane := !₂[2 * R, 0]
  have hx0 : x 0 = 2 * R := rfl
  have hRpos : 0 < 2 * R := by linarith
  have hx : 2 * R ≤ ‖x‖ := by
    calc
      2 * R = ‖x 0‖ := by
        rw [hx0, Real.norm_eq_abs, abs_of_pos hRpos]
      _ ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have hxpos : 0 < ‖x‖ := lt_of_lt_of_le hRpos hx
  have hxΩ : x ∈ Ω := by
    by_contra h
    have hlt := hball (show x ∈ Ωᶜ from h)
    rw [Metric.mem_ball, dist_zero_right] at hlt
    linarith
  have hrot : rotate x ≠ 0 := by
    intro he
    have he' : 2 * R = 0 := congrArg (fun y : Plane => y 1) he
    exact hRpos.ne' he'
  have hnum : 0 < 1 - Real.exp (-‖x‖^2 / (4 * (1 + (0 : ℝ)))) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (pow_pos hxpos 2)) (by norm_num)
  have hden : 0 < 2 * Real.pi * ‖x‖^2 := by positivity
  refine ⟨x, hxΩ, ?_⟩
  change α • (χ x • oseen (1 + 0) x) + (0 : Plane) ≠ 0
  rw [add_zero, hone x hx, one_smul, oseen]
  exact smul_ne_zero ha (smul_ne_zero (div_pos hnum hden).ne' hrot)

theorem exterior_data_nonempty :
    ∃ (Ω : Region) (χ : Plane → ℝ), Exterior Ω ∧ Cutoff Ω χ ∧ energySpace Ω 0 ∧
      Solution Ω χ 0 0 0 ∧ ∀ α : ℝ, α ≠ 0 → ∃ x ∈ Ω, velocity χ α 0 0 x ≠ 0 :=
  ⟨_, _, exterior_disk, cutoff_disk, zero_energySpace _,
    zero_solution_open exterior_disk.isOpen _, fun _ ha => truncated_nonzero cutoff_disk ha⟩

end ExteriorFlow
