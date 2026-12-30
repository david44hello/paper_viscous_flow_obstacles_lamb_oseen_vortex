-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Forcing

/-! # Hölder bounds for the actual stress tensor -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
noncomputable section
namespace ExteriorFlow

lemma tensor_norm_eq (u v : Plane) :
    ‖tensor u v‖ = ‖u‖ * ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Real.inner_apply]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (u i * v j) * (u i * v j) = (u i * u i) * (v j * v j)
  ring

private theorem continuous_tensor : Continuous (Function.uncurry tensor) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 × Fin 2 => ℝ)).comp
    (continuous_pi (f := fun p : Plane × Plane => fun ij : Fin 2 × Fin 2 => p.1 ij.1 * p.2 ij.2) ?_)
  intro ij
  change Continuous (fun p : Plane × Plane => p.1 ij.1 * p.2 ij.2)
  fun_prop

theorem tensor_estimate {f g : Field} {μ : Measure Plane} {p q : ℝ≥0∞}
    [ENNReal.HolderTriple p q 2] (hf : MemLp f p μ) (hg : MemLp g q μ) :
    MemLp (fun x => tensor (f x) (g x)) 2 μ ∧
    lpNorm (fun x => tensor (f x) (g x)) 2 μ ≤ lpNorm f p μ * lpNorm g q μ := by
  have h : ∀ᵐ x ∂μ, ‖tensor (f x) (g x)‖₊ ≤ 1 * ‖f x‖₊ * ‖g x‖₊ := by
    apply Eventually.of_forall
    intro x
    rw [one_mul]
    apply le_of_eq
    exact NNReal.eq (tensor_norm_eq _ _)
  refine ⟨MemLp.of_bilin tensor 1 hf hg continuous_tensor h, ?_⟩
  have hle := eLpNorm_le_eLpNorm_mul_eLpNorm_of_pos (f := f) (g := g)
    (p := p) (q := q) (r := 2) tensor 1 continuous_tensor h (by norm_num)
  rw [ENNReal.coe_one,one_mul] at hle
  simpa only [ENNReal.toReal_mul,toReal_eLpNorm] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top) hle

theorem four_four : ENNReal.HolderTriple 4 4 2 := by
  constructor
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

private theorem flux_estimate {Ω : Region} {χ : Plane → ℝ} (α : ℝ) {v : PathField} {t : ℝ}
    {p q : ℝ≥0∞} [ENNReal.HolderTriple p q 2]
    (hv : MemLp (v t) 4 (volume.restrict Ω))
    (hv' : MemLp (v t) p (volume.restrict Ω)) (hu : MemLp (truncated χ t) q (volume.restrict Ω)) :
    MemLp (flux χ α v t) 2 (volume.restrict Ω) ∧
    size Ω 2 (flux χ α v t) ≤ size Ω 4 (v t)^2 +
      2 * |α| * lpNorm (truncated χ t) q (volume.restrict Ω) * lpNorm (v t) p (volume.restrict Ω) := by
  let μ := volume.restrict Ω
  let a := fun x => tensor (v t x) (v t x)
  let b := fun x => tensor (truncated χ t x) (v t x)
  let c := fun x => tensor (v t x) (truncated χ t x)
  let := four_four
  obtain ⟨ha,ha'⟩ := tensor_estimate hv hv
  obtain ⟨hb,hb'⟩ := tensor_estimate hu hv'
  obtain ⟨hc,hc'⟩ := tensor_estimate hv' hu
  refine ⟨ha.add ((hb.add hc).const_smul α), ?_⟩
  unfold size
  rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num,show ENNReal.ofReal (4:ℝ) = 4 by norm_num]
  change lpNorm (a + α • (b+c)) 2 μ ≤ _
  apply (lpNorm_add_le ha (g := α • (b+c)) (by norm_num)).trans
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs]
  have hbc : lpNorm (b+c) 2 μ ≤ lpNorm b 2 μ + lpNorm c 2 μ :=
    lpNorm_add_le hb (by norm_num)
  refine add_le_add (by simpa [pow_two] using ha') ?_
  exact (mul_le_mul_of_nonneg_left (hbc.trans (add_le_add hb' hc')) (abs_nonneg α)).trans_eq
    (by ring)

theorem flux_four {Ω : Region} {χ : Plane → ℝ} (α : ℝ) {v : PathField} {t : ℝ}
    (hv : MemLp (v t) 4 (volume.restrict Ω))
    (hu : MemLp (truncated χ t) 4 (volume.restrict Ω)) :
    MemLp (flux χ α v t) 2 (volume.restrict Ω) ∧
    size Ω 2 (flux χ α v t) ≤ size Ω 4 (v t)^2 +
      2 * |α| * size Ω 4 (truncated χ t) * size Ω 4 (v t) := by
  let := four_four
  simpa only [size,show ENNReal.ofReal (4:ℝ) = 4 by norm_num] using
    flux_estimate α hv hv hu

theorem flux_uniform {Ω : Region} {χ : Plane → ℝ} (α : ℝ) {v : PathField} {t A : ℝ}
    (hA : 0 ≤ A) (ht : 0 < t)
    (hv : MemLp (v t) 4 (volume.restrict Ω)) (h2 : MemLp (v t) 2 (volume.restrict Ω))
    (hV : VortexEstimates Ω χ A) :
    size Ω 2 (flux χ α v t) ≤ size Ω 4 (v t)^2 +
      2 * |α| * (A / weight t) * size Ω 2 (v t) := by
  have hM := (hV.fourth t ht).1.aestronglyMeasurable
  have hle := hV.uniform t ht.le
  have hU := memLp_top_of_bound hM _ hle
  have htest := (flux_estimate α hv h2 hU).2
  have htop : lpNorm (truncated χ t) ⊤ (volume.restrict Ω) ≤ A / weight t := by
    rw [← toReal_eLpNorm, eLpNorm_exponent_top hM]
    exact ENNReal.toReal_le_of_le_ofReal (by unfold weight; positivity)
      (eLpNormEssSup_le_of_ae_bound hle)
  apply htest.trans
  have hId : lpNorm (v t) 2 (volume.restrict Ω) = size Ω 2 (v t) := by
    rw [size,show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
  rw [hId]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left htop (by positivity)) (size_nonneg _ _ _))

end ExteriorFlow
