-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.Bounds
public import ExteriorFlow.Statements
public import ExteriorFlow.ConvolutionPower
public import ExteriorFlow.Plane
public import ExteriorFlow.NoSlip
public import ExteriorFlow.CurlTrace
public import ExteriorFlow.CurlSize

/-! # Identifying the weak planar curl by scalar tests -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal
noncomputable section
namespace ExteriorFlow

private theorem gc_memLp_map {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {p : ℝ≥0∞} {f : Plane → E} (hf : MemLp f p volume)
    (L : E →L[ℝ] F) :
    MemLp (fun x => L (f x)) p volume := by
  have hm : AEStronglyMeasurable (fun x => L (f x)) volume :=
    L.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable
  refine (hf.const_smul ‖L‖).mono hm ?_
  filter_upwards with x
  change ‖L (f x)‖ ≤ ‖‖L‖ • f x‖
  rw [norm_smul, Real.norm_of_nonneg (norm_nonneg L)]
  exact L.le_opNorm _

private theorem gc_memLp_coord {ι : Type} [Fintype ι]
    {p : ℝ≥0∞} {f : Plane → EuclideanSpace ℝ ι}
    (hf : MemLp f p volume) (i : ι) :
    MemLp (fun x => f x i) p volume := by
  classical
  let L : EuclideanSpace ℝ ι →ₗ[ℝ] ℝ :=
    { toFun := fun v => v i
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact gc_memLp_map hf L.toContinuousLinearMap

private theorem gc_integrable_mul_compact {E : Type} [Zero E]
    {p : ℝ≥0∞} {f g : Plane → ℝ} {a : Plane → E}
    (hp : 2 ≤ p) (hf : MemLp f p volume)
    (hg : Continuous g) (ha : HasCompactSupport a)
    (hz : ∀ x, a x = 0 → g x = 0) :
    Integrable (fun x => f x * g x) volume := by
  classical
  let s := tsupport a
  have hs : IsCompact s := ha
  let : IsFiniteMeasure (volume.restrict s) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact hs.measure_lt_top⟩
  have hfp : MemLp f p (volume.restrict s) :=
    hf.mono_measure Measure.restrict_le_self
  have hf₂ : MemLp f 2 (volume.restrict s) :=
    hfp.mono_exponent hp
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn hg.continuousOn
  have hg₂ : MemLp g 2 (volume.restrict s) := by
    refine MemLp.of_bound hg.aestronglyMeasurable C ?_
    exact ae_restrict_of_forall_mem hs.measurableSet hC
  have hint : IntegrableOn (fun x => f x * g x) s volume :=
    hf₂.integrable_mul hg₂
  have hi : Integrable (s.indicator (fun x => f x * g x)) volume :=
    (integrable_indicator_iff hs.measurableSet).2 hint
  have heq : s.indicator (fun x => f x * g x) = fun x => f x * g x := by
    funext x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx]
    · have hax : a x = 0 := by
        by_contra hne
        exact hx (subset_closure (show x ∈ Function.support a from hne))
      rw [Set.indicator_of_notMem hx, hz x hax, mul_zero]
  rw [heq] at hi
  exact hi

private theorem gc_integrable_test {f φ : Plane → ℝ}
    (hf : MemLp f 2 volume) (hφ : scalarTest univ φ) :
    Integrable (fun x => f x * φ x) volume := by
  exact gc_integrable_mul_compact le_rfl hf hφ.1.continuous hφ.2.1
    (fun _ h => h)

private theorem gc_integrable_partial {u : Field} {φ : Plane → ℝ}
    (hu : MemLp u 4 volume) (hφ : scalarTest univ φ) (i j : Fin 2) :
    Integrable (fun x => u x i * partialAt j φ x) volume := by
  have hd : Continuous (fderiv ℝ φ) :=
    hφ.1.continuous_fderiv (by simp)
  have hc : HasCompactSupport (fderiv ℝ φ) := by
    apply HasCompactSupport.fderiv
    exact hφ.2.1
  have hp : Continuous (partialAt j φ) :=
    hd.clm_apply continuous_const
  refine gc_integrable_mul_compact (by norm_num) (gc_memLp_coord hu i)
    hp hc ?_
  intro x hx
  simp [partialAt, hx]

private theorem gc_curl_pairing {u : Field}
    (hu : MemLp u 4 volume) (hg : ∃ G, weakJac univ u G)
    {φ : Plane → ℝ} (hφ : scalarTest univ φ) :
    (∫ x, curl u x * φ x) = -dotIntegral univ u (perpTest φ) := by
  have hG := grad_of_exists hg
  have hG₂ := hG.1
  rw [Measure.restrict_univ] at hG₂
  have hGI (i j : Fin 2) :
      Integrable (fun x => grad univ u x (i,j) * φ x) volume :=
    gc_integrable_test (gc_memLp_coord hG₂ (i,j)) hφ
  have hUI (i j : Fin 2) :
      Integrable (fun x => u x i * partialAt j φ x) volume :=
    gc_integrable_partial hu hφ i j
  have h10 := hG.2 φ hφ 1 0
  have h01 := hG.2 φ hφ 0 1
  rw [Measure.restrict_univ] at h10 h01
  unfold dotIntegral
  rw [Measure.restrict_univ]
  simp only [curl, sub_mul, curl_inner_perpTest]
  rw [integral_sub (hGI 1 0) (hGI 0 1),
      integral_sub (hUI 1 0) (hUI 0 1), h10, h01]
  ring

private theorem gc_scalar_zero_of_test_integrals {d : Plane → ℝ}
    (hd : MemLp d 2 volume)
    (ht : ∀ φ, scalarTest univ φ → (∫ x, d x * φ x) = 0) :
    ∀ᵐ x ∂volume, d x = 0 := by
  let J : ℝ →ₗ[ℝ] Matrix2 :=
    { toFun := fun r => WithLp.toLp 2 (fun _ => r)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let A : Plane → Matrix2 := fun x => J (d x)
  have hA : weakJac univ (0 : Field) A := by
    constructor
    · rw [Measure.restrict_univ]
      exact gc_memLp_map hd J.toContinuousLinearMap
    · intro φ hφ i j
      change (∫ x in (univ : Region), (0 : ℝ) * partialAt j φ x) =
        -(∫ x in (univ : Region), d x * φ x)
      rw [Measure.restrict_univ, ht φ hφ]
      simp
  have h0 : weakJac univ (0 : Field) (0 : Plane → Matrix2) := by
    constructor
    · rw [← sub_self A]
      exact hA.1.sub hA.1
    · intro φ hφ i j
      change (∫ x in (univ : Region), (0 : ℝ) * partialAt j φ x) =
        -(∫ x in (univ : Region), (0 : ℝ) * φ x)
      simp
  have he := weakJac_unique isOpen_univ hA h0
  rw [Measure.restrict_univ] at he
  filter_upwards [he] with x hx
  exact congrArg (fun v : Matrix2 => v (0,0)) hx

theorem distributional_curl_agrees {u : Field} {w : Plane → ℝ}
    (hu : MemLp u 4 volume) (hg : ∃ G, weakJac univ u G) (hw : MemLp w 2 volume)
    (he : ∀ φ, scalarTest univ φ →
      (∫ x, w x * φ x) = -dotIntegral univ u (perpTest φ)) :
    w =ᵐ[volume] curl u := by
  have hc : MemLp (curl u) 2 volume := (curl_size hg).1
  have hd : MemLp (fun x => w x - curl u x) 2 volume :=
    hw.sub hc
  have hzero : ∀ᵐ x ∂volume, w x - curl u x = 0 := by
    refine gc_scalar_zero_of_test_integrals hd ?_
    intro φ hφ
    simp only [sub_mul]
    rw [integral_sub (gc_integrable_test hw hφ) (gc_integrable_test hc hφ),
        he φ hφ, gc_curl_pairing hu hg hφ, sub_self]
  filter_upwards [hzero] with x hx
  exact sub_eq_zero.mp hx

end ExteriorFlow
