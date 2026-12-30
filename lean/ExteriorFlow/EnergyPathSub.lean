-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.EnergyForm
public import ExteriorFlow.Bounds
public import ExteriorFlow.FromFields

/-! # Time regularity of the difference of solutions -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem inL2_sub {Ω : Region} {f g : Field}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω)) :
    inL2 Ω (f - g) = inL2 Ω f - inL2 Ω g := by
  unfold inL2
  rw [dite_eq_left (hf.sub hg), dite_eq_left hf, dite_eq_left hg, MemLp.toLp_sub]

private theorem size_sub_le {Ω : Region} {f g h : Plane → Matrix2}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (heq : h =ᵐ[volume.restrict Ω] f - g) :
    size Ω 2 h ≤ size Ω 2 f + size Ω 2 g := by
  unfold size
  have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hfg : AEStronglyMeasurable (f - g) (volume.restrict Ω) :=
    (hf.sub hg).aestronglyMeasurable
  have hh : AEStronglyMeasurable h (volume.restrict Ω) :=
    hfg.congr heq.symm
  have hcongr : lpNorm h 2 (volume.restrict Ω) =
      lpNorm (f - g) 2 (volume.restrict Ω) := by
    simp [lpNorm, eLpNorm_congr_ae heq]
  rw [htwo, hcongr, sub_eq_add_neg]
  calc
    _ ≤ lpNorm f 2 (volume.restrict Ω) +
        lpNorm (-g) 2 (volume.restrict Ω) := by
      exact lpNorm_add_le hf (by norm_num)
    _ = _ := by rw [lpNorm_neg]

private theorem size_sub_sq_le {Ω : Region} {f g h : Plane → Matrix2}
    (hf : MemLp f 2 (volume.restrict Ω))
    (hg : MemLp g 2 (volume.restrict Ω))
    (heq : h =ᵐ[volume.restrict Ω] f - g) :
    size Ω 2 h ^ 2 ≤ 2 * size Ω 2 f ^ 2 + 2 * size Ω 2 g ^ 2 := by
  calc
    size Ω 2 h ^ 2 ≤ (size Ω 2 f + size Ω 2 g) ^ 2 :=
      pow_le_pow_left₀ (size_nonneg Ω 2 h) (size_sub_le hf hg heq) 2
    _ ≤ 2 * size Ω 2 f ^ 2 + 2 * size Ω 2 g ^ 2 := by
      nlinarith only [sq_nonneg (size Ω 2 f - size Ω 2 g)]

theorem difference_path {Ω : Region} {χ : Plane → ℝ} {α : ℝ} {v₀ : Field}
    {v w : PathField} (hv : Solution Ω χ α v₀ v) (hw : Solution Ω χ α v₀ w)
    (hsub : ∀ f g, energySpace Ω f → energySpace Ω g → energySpace Ω (f-g))
    (hgrad : ∀ f g, formSpace Ω f → formSpace Ω g →
      formSpace Ω (f-g) ∧ grad Ω (f-g) =ᵐ[volume.restrict Ω] grad Ω f - grad Ω g) :
    EnergyPath Ω (w-v) := by
  have hforms : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      formSpace Ω (w t) ∧ formSpace Ω (v t) := by
    filter_upwards [hw.noSlip, hv.noSlip] with t hwt hvt
    exact ⟨hwt.1, hvt.1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    exact hsub (w t) (v t) (hw.finite t ht) (hv.finite t ht)
  · apply (hw.continuous.sub hv.continuous).congr
    intro t ht
    simp only [Pi.sub_apply, inL2_sub (hw.finite t ht).1 (hv.finite t ht).1]
  · filter_upwards [hforms] with t ht
    exact (hgrad (w t) (v t) ht.1 ht.2).1
  · intro T hT
    refine ⟨fun t => 2 * enstrophy Ω w t + 2 * enstrophy Ω v t, ?_, ?_⟩
    · have hiw := (solution_profiles hw).locally_integrable T hT.le
      have hiv := (solution_profiles hv).locally_integrable T hT.le
      exact (hiw.const_mul 2).add (hiv.const_mul 2)
    · have hsubT : Ioo (0 : ℝ) T ⊆ Ioi (0 : ℝ) :=
        fun _ ht => ht.1
      have hle : volume.restrict (Ioo 0 T) ≤ volume.restrict (Ioi (0 : ℝ)) :=
        Measure.restrict_mono hsubT le_rfl
      have hformsT : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
          formSpace Ω (w t) ∧ formSpace Ω (v t) :=
        hforms.filter_mono (ae_mono hle)
      filter_upwards [hformsT] with t ht
      obtain ⟨hform, heq⟩ := hgrad (w t) (v t) ht.1 ht.2
      refine ⟨(grad_of_exists hform.2.1).1, ?_⟩
      exact size_sub_sq_le (grad_of_exists ht.1.2.1).1
        (grad_of_exists ht.2.2.1).1 heq

end ExteriorFlow
