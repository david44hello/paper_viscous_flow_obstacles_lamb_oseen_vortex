-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Forcing
public import ExteriorFlow.Stress

/-! # General Hölder estimates for planar transport -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

open scoped ENNReal NNReal

private theorem continuous_planar_tensor : Continuous (Function.uncurry tensor) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin 2 => ℝ)).comp
    (continuous_pi (f := fun p : Plane × Plane => fun ij : Fin 2 × Fin 2 => p.1 ij.1 * p.2 ij.2) ?_)
  intro ij
  change Continuous (fun p : Plane × Plane => p.1 ij.1 * p.2 ij.2)
  fun_prop

theorem tensor_lp {f g : Field} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (fun x => tensor (f x) (g x)) r volume ∧
    lpNorm (fun x => tensor (f x) (g x)) r volume ≤ lpNorm f p volume * lpNorm g q volume := by
  have h : ∀ᵐ x ∂volume, ‖tensor (f x) (g x)‖₊ ≤ 1 * ‖f x‖₊ * ‖g x‖₊ := by
    apply Eventually.of_forall
    intro x
    rw [one_mul]
    apply le_of_eq
    exact NNReal.eq (tensor_norm_eq _ _)
  refine ⟨MemLp.of_bilin tensor 1 hf hg continuous_planar_tensor h, ?_⟩
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm (f := f) (g := g)
    (p := p) (q := q) (r := r) tensor 1 continuous_planar_tensor
    hf.aestronglyMeasurable hg.aestronglyMeasurable h
  rw [ENNReal.coe_one,one_mul] at hle
  simpa only [ENNReal.toReal_mul,toReal_eLpNorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle

theorem transport_lp {f : Plane → ℝ} {g : Field} {p q r : ℝ≥0∞}
    [ENNReal.HolderTriple p q r] (hf : MemLp f p volume) (hg : MemLp g q volume) :
    MemLp (fun x => f x • g x) r volume ∧
    lpNorm (fun x => f x • g x) r volume ≤ lpNorm f p volume * lpNorm g q volume := by
  have he := eLpNorm_smul_le_mul_eLpNorm (p := p) (q := q) (r := r)
    hf.aestronglyMeasurable hg.aestronglyMeasurable
  refine ⟨hf.smul hg, ?_⟩
  change lpNorm (f • g) r volume ≤ _
  simpa only [ENNReal.toReal_mul,toReal_eLpNorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) he

end ExteriorFlow
