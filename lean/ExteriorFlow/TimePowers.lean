-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.TensorLp
public import ExteriorFlow.CurlSize
public import ExteriorFlow.HeatPowers
public import ExteriorFlow.GaussianSize

/-! # Space norms with time-dependent power bounds -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

variable {E : Type} [NormedAddCommGroup E] {p q r : ℝ≥0∞} {a b : ℝ}

theorem LpPower.finite {f : ℝ → Plane → E} (h : LpPower p a f) {t : ℝ} (ht : 0 < t) :
    MemLp (f t) p volume := by
  obtain ⟨_,_,h⟩ := h
  exact (h _ ht).1

theorem LpPower.add {f g : ℝ → Plane → E} (hf : LpPower p a f)
    (hg : LpPower p a g) (hp : 1 ≤ p) : LpPower p a (f+g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,by positivity,?_⟩
  intro t ht
  obtain ⟨hu,hu'⟩ := hf t ht
  obtain ⟨hv,hv'⟩ := hg t ht
  refine ⟨hu.add hv,?_⟩
  rw [add_mul]
  exact (lpNorm_add_le hu hp).trans (add_le_add hu' hv')

theorem LpPower.scale [NormedSpace ℝ E] {f : ℝ → Plane → E} (hf : LpPower p a f) (c : ℝ) :
    LpPower p a (c • f) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨(|c|+1)*C,by positivity,?_⟩
  intro t ht
  obtain ⟨hu,hu'⟩ := hf t ht
  refine ⟨hu.const_smul c,?_⟩
  rw [Pi.smul_apply,lpNorm_const_smul,coe_nnNorm,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul (by linarith) hu' lpNorm_nonneg (by positivity)

private theorem product_power {C D x y t : ℝ} (ht : 0 < t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : x ≤ C * t^a) (hv : y ≤ D * t^b) :
    x * y ≤ C * D * t^(a+b) := by
  refine (mul_le_mul hu hv hy (hx.trans hu)).trans_eq ?_
  rw [Real.rpow_add ht]
  ring

theorem LpPower.tensor_bound {f g : PathField} (hf : LpPower p a f) (hg : LpPower q b g)
    (h : ENNReal.HolderTriple p q r) :
    LpPower r (a+b) (fun t x => tensor (f t x) (g t x)) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,by positivity,?_⟩
  intro t ht
  obtain ⟨hu,hu'⟩ := hf t ht
  obtain ⟨hv,hv'⟩ := hg t ht
  obtain ⟨hm,hb⟩ := tensor_lp (r := r) hu hv
  exact ⟨hm,hb.trans (product_power ht lpNorm_nonneg lpNorm_nonneg hu' hv')⟩

theorem LpPower.transport {f : Vorticity} {g : PathField}
    (hf : LpPower p a f) (hg : LpPower q b g)
    (h : ENNReal.HolderTriple p q r) :
    LpPower r (a+b) (fun t x => f t x • g t x) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C*D,by positivity,?_⟩
  intro t ht
  obtain ⟨hu,hu'⟩ := hf t ht
  obtain ⟨hv,hv'⟩ := hg t ht
  obtain ⟨hm,hb⟩ := transport_lp (r := r) hu hv
  exact ⟨hm,hb.trans (product_power ht lpNorm_nonneg lpNorm_nonneg hu' hv')⟩

end ExteriorFlow
