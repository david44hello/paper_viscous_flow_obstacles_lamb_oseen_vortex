-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.EnergySetup
public import ExteriorFlow.Convection
public import ExteriorFlow.EnergySkew

/-! # Testing the difference of two energy solutions -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α A : ℝ} {v₀ : Field} {v w : PathField}

theorem difference_estimates (ho : IsOpen Ω) (hχ : Cutoff Ω χ) (ha : VortexEstimates Ω χ A)
    (hp : TransportByParts Ω) (hr : EnergyRule Ω) (hl : Ladyzhenskaya Ω) :
    DifferenceEstimates Ω χ α v₀ := by
  intro v w hv hw T ht
  obtain ⟨hac,hid⟩ := difference_energy_rule ho hχ ha hl hr hv hw ht
  obtain ⟨B,hB,hb⟩ := hl
  have hA := ha.positive
  refine ⟨hac,B^2+2*(|α| * A),by positivity,?_⟩
  have hsub : volume.restrict (Ioo 0 T) ≤ volume.restrict (Ioi (0:ℝ)) :=
    Measure.restrict_mono Ioo_subset_Ioi_self le_rfl
  filter_upwards [hv.noSlip.filter_mono (ae_mono hsub),hw.noSlip.filter_mono (ae_mono hsub),
    hid,ae_restrict_mem measurableSet_Ioo] with t hv' hw' he htt
  let d := w t - v t
  let u := velocity χ α w t
  let b := velocity χ α v t
  let J := α • jac (truncated χ t) + grad Ω (v t)
  have ht0 := htt.1.le
  obtain ⟨hd,hde⟩ := form_space_sub ho hw'.1 hv'.1
  obtain ⟨hd₄,hq⟩ := hb d hd
  have hbg := (ha.local_fourth t ht0).1.const_smul α
  have hu₄ : MemLp u 4 (volume.restrict Ω) := hbg.add (hb _ hw'.1).1
  have hb₄ : MemLp b 4 (volume.restrict Ω) := hbg.add (hb _ hv'.1).1
  have hsol : solenoidal Ω u := hw.equation.1 _ ht0
  have heq : u - b = d := by simp [u,b,d,velocity]
  have hg : grad Ω u =ᵐ[volume.restrict Ω] grad Ω d + J := by
    filter_upwards [grad_velocity ho hχ ha α ht0 hw'.1,hde] with x hu hx
    unfold u velocity d J
    simp only [Pi.add_apply,Pi.sub_apply] at hu hx ⊢
    rw [hu,hx]
    abel
  have hgj : grad Ω b =ᵐ[volume.restrict Ω] J := grad_velocity ho hχ ha α ht0 hv'.1
  have hj : weakJac Ω b J := by
    have hs := smooth_truncated hχ ht0
    have hG : MemLp (jac (α • truncated χ t)) 2 (volume.restrict Ω) := by
      rw [jac_smul hs]
      exact (ha.gradient t ht0).1.const_smul α
    have hh := smooth_sum_weakJac (f := α • truncated χ t) hv'.1.1.1
      hv'.1.2.1 (hs.const_smul α) hG
    rw [jac_smul hs] at hh
    exact hh
  have hpair := difference_stress hp hsol hu₄ hb₄ hj hd heq hg hgj
  have h₁ := transport_bound htt.1.le ha hd hd₄ hv'.1 α
  have h₂ := mul_le_mul_of_nonneg_right hq (size_nonneg Ω 2 (grad Ω (v t)))
  change deriv (energy Ω (w-v)) t / 2 =
    fieldPair Ω (quadratic u - grad Ω u - (quadratic b - grad Ω b)) d at he
  rw [hpair] at he
  change deriv (energy Ω (w-v)) t ≤
    ((B^2+2*(|α| * A))*size Ω 2 (grad Ω (v t))^2 +
      (B^2+2*(|α| * A))/(1+t))*size Ω 2 d ^ 2
  apply difference_arithmetic (size_nonneg Ω 2 d) (size_nonneg Ω 2 (grad Ω d))
    (size_nonneg Ω 2 (grad Ω (v t))) ht0 (mul_nonneg (abs_nonneg α) ha.positive.le) hB.le
  change -dotIntegral Ω (quadratic d) J ≤ _ at h₁
  linarith only [he,h₁,h₂]

end ExteriorFlow
