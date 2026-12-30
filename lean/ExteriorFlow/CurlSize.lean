-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.NoSlip

/-! # A square norm bound for the scalar curl -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem curl_coord_bound {G : Plane → Matrix2}
    (hG : MemLp G 2 volume) (i : Fin 2 × Fin 2) :
    MemLp (fun x => G x i) 2 volume ∧
      eLpNorm (fun x => G x i) 2 volume ≤ eLpNorm G 2 volume := by
  have hc : Continuous (fun A : Matrix2 => A i) := by
    fun_prop
  have hm : AEStronglyMeasurable (fun x => G x i) volume :=
    hc.comp_aestronglyMeasurable hG.aestronglyMeasurable
  have hb : ∀ᵐ x ∂(volume : Measure Plane), ‖G x i‖ ≤ ‖G x‖ := by
    refine ae_of_all _ fun x => ?_
    apply PiLp.norm_apply_le
  refine ⟨hG.mono hm hb, ?_⟩
  exact eLpNorm_mono_ae hm hb

private theorem curl_size_two_eq {E : Type} [NormedAddCommGroup E]
    {f : Plane → E} (_hf : MemLp f 2 volume) :
    size univ 2 f = (eLpNorm f 2 volume).toReal := by
  simp [size, lpNorm]

theorem curl_size {v : Field} (hv : ∃ G, weakJac univ v G) :
    MemLp (curl v) 2 volume ∧ size univ 2 (curl v) ≤ 2 * size univ 2 (grad univ v) := by
  have hG : MemLp (grad univ v) 2 volume := by
    simpa only [Measure.restrict_univ] using (grad_of_exists hv).1
  obtain ⟨h₁, hb₁⟩ := curl_coord_bound hG (1, 0)
  obtain ⟨h₂, hb₂⟩ := curl_coord_bound hG (0, 1)
  have hc : MemLp (curl v) 2 volume := h₁.sub h₂
  refine ⟨hc, ?_⟩
  have hle : eLpNorm (curl v) 2 volume ≤
      eLpNorm (grad univ v) 2 volume + eLpNorm (grad univ v) 2 volume := by
    refine le_trans ?_ (add_le_add hb₁ hb₂)
    exact eLpNorm_sub_le (by norm_num : 1 ≤ (2 : ENNReal))
  have hfin : eLpNorm (grad univ v) 2 volume ≠ ⊤ := by
    exact hG.eLpNorm_ne_top
  rw [curl_size_two_eq hc, curl_size_two_eq hG]
  calc
    (eLpNorm (curl v) 2 volume).toReal ≤
        (eLpNorm (grad univ v) 2 volume +
          eLpNorm (grad univ v) 2 volume).toReal :=
      ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hfin⟩) hle
    _ = 2 * (eLpNorm (grad univ v) 2 volume).toReal := by
      rw [ENNReal.toReal_add hfin hfin, two_mul]

end ExteriorFlow
