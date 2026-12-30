-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.ProjectionPair
public import ExteriorFlow.Bounds
public import ExteriorFlow.EnergyForm

/-! # Norm control and linearity of the form pairings -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {F G H : Plane → Matrix2}

theorem form_sub_left (hF : MemLp F 2 (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω))
    (hH : MemLp H 2 (volume.restrict Ω)) :
    dotIntegral Ω (F-G) H = dotIntegral Ω F H - dotIntegral Ω G H := by
  unfold dotIntegral
  simp only [Pi.sub_apply,inner_sub_left]
  exact integral_sub (integrable_field_inner hF hH) (integrable_field_inner hG hH)

theorem form_add_left (hF : MemLp F 2 (volume.restrict Ω)) (hG : MemLp G 2 (volume.restrict Ω))
    (hH : MemLp H 2 (volume.restrict Ω)) :
    dotIntegral Ω (F+G) H = dotIntegral Ω F H + dotIntegral Ω G H := by
  unfold dotIntegral
  simp only [Pi.add_apply,inner_add_left]
  exact integral_add (integrable_field_inner hF hH) (integrable_field_inner hG hH)

theorem form_self (hF : MemLp F 2 (volume.restrict Ω)) :
    dotIntegral Ω F F = size Ω 2 F ^ 2 := by
  rw [dotIntegral_eq_inner hF hF,real_inner_self_eq_norm_sq,norm_toLp_eq_size hF]

theorem form_smul_left (Ω : Region) (c : ℝ) (F G : Plane → Matrix2) :
    dotIntegral Ω (c • F) G = c * dotIntegral Ω F G := by
  simp only [dotIntegral,Pi.smul_apply,real_inner_smul_left,integral_const_mul]

theorem form_smul_right (Ω : Region) (c : ℝ) (F G : Plane → Matrix2) :
    dotIntegral Ω F (c • G) = c * dotIntegral Ω F G := by
  simp only [dotIntegral,Pi.smul_apply,real_inner_smul_right,integral_const_mul]

theorem form_ae_left (hh : F =ᵐ[volume.restrict Ω] G) (H : Plane → Matrix2) :
    dotIntegral Ω F H = dotIntegral Ω G H := by
  apply integral_congr_ae
  filter_upwards [hh] with x hx
  rw [hx]

theorem form_ae_right (F : Plane → Matrix2) (hh : G =ᵐ[volume.restrict Ω] H) :
    dotIntegral Ω F G = dotIntegral Ω F H := by
  apply integral_congr_ae
  filter_upwards [hh] with x hx
  rw [hx]

theorem time_control_congr {f g : FluxPath} (hf : SquareControl Ω f)
    (h : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), f r =ᵐ[volume.restrict Ω] g r) :
    SquareControl Ω g := by
  intro T hT
  obtain ⟨k,hi,hk⟩ := hf T hT
  refine ⟨k,hi,?_⟩
  have hsub : volume.restrict (Ioo 0 T) ≤ volume.restrict (Ioi (0:ℝ)) :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  filter_upwards [hk,h.filter_mono (ae_mono hsub)] with r hr he
  refine ⟨(memLp_congr_ae he).mp hr.1,?_⟩
  unfold size
  rw [← toReal_eLpNorm,← eLpNorm_congr_ae he]
  exact hr.2

theorem gradient_square_control {v : PathField} (hp : Profiles (energy Ω v) (enstrophy Ω v))
    (hx : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), formSpace Ω (v t)) :
    SquareControl Ω (fun t => grad Ω (v t)) := by
  intro T ht
  refine ⟨enstrophy Ω v,hp.locally_integrable T ht.le,?_⟩
  have hsub : volume.restrict (Ioo 0 T) ≤ volume.restrict (Ioi (0:ℝ)) :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  filter_upwards [hx.filter_mono (ae_mono hsub)] with t h
  exact ⟨(grad_of_exists h.2.1).1,le_rfl⟩

end ExteriorFlow
