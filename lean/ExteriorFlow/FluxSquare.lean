-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.FromFields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Forcing
public import ExteriorFlow.Stress
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.L4Time

/-! # Square control of the perturbation flux -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem flux_square_bound {f u K g : ℝ}
    (hf : 0 ≤ f) (hb : f ≤ u ^ 2 + K * u) (hu : u ^ 4 ≤ g) :
    f ^ 2 ≤ 4 * g + K ^ 4 := by
  calc
    f ^ 2 ≤ (u ^ 2 + K * u) ^ 2 := pow_le_pow_left₀ hf hb 2
    _ ≤ 4 * u ^ 4 + K ^ 4 := by
      nlinarith only [sq_nonneg (u ^ 2 - K * u),
        sq_nonneg (u ^ 2 - K ^ 2), sq_nonneg (u ^ 2)]
    _ ≤ 4 * g + K ^ 4 := by linarith only [hu]

theorem perturbation_flux_square {Ω : Region} {χ : Plane → ℝ} {α A : ℝ}
    {v₀ : Field} {v : PathField}
    (hv : Solution Ω χ α v₀ v) (ha : VortexEstimates Ω χ A)
    (hL : Ladyzhenskaya Ω) : SquareControl Ω (flux χ α v) := by
  intro T hT
  obtain ⟨g, hg, hgb⟩ := quartic_majorant hv hL T hT
  let K : ℝ := 2 * |α| * A
  refine ⟨fun t => 4 * g t + K ^ 4, ?_, ?_⟩
  · have hc : IntervalIntegrable (fun _ : ℝ => K ^ 4) volume 0 T :=
      continuous_const.intervalIntegrable _ _
    exact (hg.const_mul (4 : ℝ)).add hc
  · filter_upwards [hgb, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    obtain ⟨hu, huA⟩ := ha.local_fourth t (le_of_lt hmem.1)
    obtain ⟨hf, hb⟩ := flux_four (v := v) (t := t) (χ := χ) α ht.1 hu
    refine ⟨hf, ?_⟩
    refine flux_square_bound (K := K) (size_nonneg Ω 2 (flux χ α v t)) ?_ ht.2
    have hmul :
        2 * |α| * size Ω 4 (truncated χ t) * size Ω 4 (v t) ≤
          K * size Ω 4 (v t) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left huA (by positivity))
        (size_nonneg Ω 4 (v t))
    exact hb.trans (add_le_add le_rfl hmul)

end ExteriorFlow
