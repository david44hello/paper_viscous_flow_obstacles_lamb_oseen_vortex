-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.LimitBounds
public import ExteriorFlow.RemovePoint
public import ExteriorFlow.GradientScale

/-! # Identification of the rescaled equations in both frames -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem gradient_on_positive_times (s : ℝ) (hs : 0 < s) :
    ∃ L > 0, ∀ t ≥ s, size univ 2 (jac (oseen t)) ≤ L := by
  let M := size univ 2 (jac (oseen 1))
  have hM : 0 ≤ M := size_nonneg _ _ _
  refine ⟨(Real.sqrt s)⁻¹ * M + 1,by positivity,?_⟩
  intro t ht
  rw [(fundamental_gradient_scale (oseen_gradient zero_lt_one) (hs.trans_le ht)).2]
  have h := one_div_le_one_div_of_le (Real.sqrt_pos.mpr hs) (Real.sqrt_le_sqrt ht)
  simp only [one_div] at h
  exact (mul_le_mul_of_nonneg_right h hM).trans (le_add_of_nonneg_right zero_le_one)

theorem limit_passage {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v : PathField}
    (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A)
    (hl : Ladyzhenskaya Ω) (hp : PointTests) (hl' : Ladyzhenskaya univ)
    (hv : Solution Ω χ α v₀ v) (hreg : ∀ t > 0, formSpace Ω (v t)) :
    LimitPassage Ω v α := by
  intro T hT z β hz V hc
  have hb := plane_bounds_of_limit hc hl' β gradient_on_positive_times
  exact ⟨hb.gradient,remove_point hb hp
    (fun _ h => punctured_equation ho hχ ha hl hv hreg hT hz hc hb h),
    fixed_approximation ho hχ hT hz hc⟩

theorem rescaling_inputs {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field}
    {S : ℝ → Field → Field} (ho : IsOpen Ω) (hχ : Cutoff Ω χ)
    (ha : VortexEstimates Ω χ A) (hl : Ladyzhenskaya Ω) (hl' : Ladyzhenskaya univ)
    (hd : DenseStreams) (hstream : StreamPotential) (hball : BallInterpolation)
    (hsp : SpatialRellich) : RescalingInputs Ω χ α v₀ S := by
  have hp := point_tests hstream
  exact ⟨hd,hp,hball,hsp,fun _ _ hv he => limit_passage ho hχ ha hl hp hl' hv he.regular.1⟩

end ExteriorFlow
