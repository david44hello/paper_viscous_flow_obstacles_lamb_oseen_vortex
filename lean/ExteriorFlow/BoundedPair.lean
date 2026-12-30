-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields
public import ExteriorFlow.NoSlip
public import ExteriorFlow.Pairing
public import ExteriorFlow.Forcing
public import ExteriorFlow.Stress
public import ExteriorFlow.TensorTriple

/-! # Difference of local quadratic stresses against a bounded matrix test -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem tensor_sub_pair (a b c d : Plane) :
    tensor a b - tensor c d = tensor (a - c) b + tensor c (b - d) := by
  ext ⟨i, j⟩
  change a i * b j - c i * d j =
    (a i - c i) * b j + c i * (b j - d j)
  ring

private theorem continuous_pair_tensor :
    Continuous (fun z : Plane × Plane => tensor z.1 z.2) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  change Tendsto (fun z : Plane × Plane => tensor z.1 z.2)
    (𝓝 p) (𝓝 (tensor p.1 p.2))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hc : Continuous (fun z : Plane × Plane =>
      ‖z.1 - p.1‖ * ‖z.2‖ + ‖p.1‖ * ‖z.2 - p.2‖) := by
    fun_prop
  have ht : Tendsto (fun z : Plane × Plane =>
      ‖z.1 - p.1‖ * ‖z.2‖ + ‖p.1‖ * ‖z.2 - p.2‖) (𝓝 p) (𝓝 0) := by
    simpa using hc.tendsto p
  refine squeeze_zero (fun z => norm_nonneg _) (fun z => ?_) ht
  simpa only [tensor_sub_pair, tensor_norm_eq] using
    norm_add_le (tensor (z.1 - p.1) z.2) (tensor p.1 (z.2 - p.2))

private theorem integrable_tensor_pair {Ω : Region} {a b : Field}
    {G : Plane → Matrix2} {M : ℝ}
    (ha : MemLp a 2 (volume.restrict Ω))
    (hb : MemLp b 2 (volume.restrict Ω))
    (hg : Continuous G) (hM : ∀ x, ‖G x‖ ≤ M) :
    Integrable (fun x => inner ℝ (tensor (a x) (b x)) (G x))
      (volume.restrict Ω) := by
  have ht : AEStronglyMeasurable (fun x => tensor (a x) (b x))
      (volume.restrict Ω) :=
    continuous_pair_tensor.comp_aestronglyMeasurable
      (ha.aestronglyMeasurable.prodMk hb.aestronglyMeasurable)
  have hi : Continuous (fun p : Matrix2 × Matrix2 => inner ℝ p.1 p.2) := by
    fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x => inner ℝ (tensor (a x) (b x)) (G x))
      (volume.restrict Ω) :=
    hi.comp_aestronglyMeasurable (ht.prodMk hg.aestronglyMeasurable)
  have hmul : Integrable (fun x => ‖a x‖ * ‖b x‖) (volume.restrict Ω) :=
    ha.norm.integrable_mul hb.norm
  refine (hmul.mul_const M).mono' hmeas ?_
  filter_upwards with x
  calc
    ‖inner ℝ (tensor (a x) (b x)) (G x)‖
        ≤ ‖tensor (a x) (b x)‖ * ‖G x‖ := norm_inner_le_norm _ _
    _ ≤ ‖tensor (a x) (b x)‖ * M :=
      mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _)
    _ = ‖a x‖ * ‖b x‖ * M := by rw [tensor_norm_eq]

theorem dotIntegral_on_ball {R : ℝ} {G : Plane → Matrix2}
    (hz : tsupport G ⊆ Metric.ball 0 R) (F : Plane → Matrix2) :
    dotIntegral univ F G = dotIntegral (Metric.ball 0 R) F G := by
  have hball : MeasurableSet (Metric.ball (0 : Plane) R) :=
    Metric.isOpen_ball.measurableSet
  unfold dotIntegral
  rw [Measure.restrict_univ, ← integral_indicator hball]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ Metric.ball (0 : Plane) R
  · rw [Set.indicator_of_mem hx]
  · have hzero : G x = 0 := by
      by_contra hne
      apply hx
      apply hz
      change x ∈ closure (Function.support G)
      exact subset_closure (show x ∈ Function.support G from hne)
    rw [Set.indicator_of_notMem hx, hzero, inner_zero_right]

private theorem stress_pair_split {Ω : Region} {u v : Field}
    {G : Plane → Matrix2} {M : ℝ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hv : MemLp v 2 (volume.restrict Ω))
    (hg : Continuous G) (hb : ∀ x, ‖G x‖ ≤ M) :
    dotIntegral Ω (fun x => tensor (u x) (u x)) G -
      dotIntegral Ω (fun x => tensor (v x) (v x)) G =
    dotIntegral Ω (fun x => tensor ((u - v) x) (u x)) G +
      dotIntegral Ω (fun x => tensor (v x) ((u - v) x)) G := by
  have hd : MemLp (u - v) 2 (volume.restrict Ω) := hu.sub hv
  unfold dotIntegral
  rw [← integral_sub (integrable_tensor_pair hu hu hg hb)
      (integrable_tensor_pair hv hv hg hb),
    ← integral_add (integrable_tensor_pair hd hu hg hb)
      (integrable_tensor_pair hv hd hg hb)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Pi.sub_apply, ← inner_sub_left, tensor_sub_pair, inner_add_left]

theorem stress_pair_difference {R : ℝ} {u v : Field} {G : Plane → Matrix2} {M : ℝ}
    (hm : 0 ≤ M) (hu : MemLp u 2 (volume.restrict (Metric.ball 0 R)))
    (hv : MemLp v 2 (volume.restrict (Metric.ball 0 R)))
    (hg : Continuous G) (hz : tsupport G ⊆ Metric.ball 0 R)
    (hb : ∀ x, ‖G x‖ ≤ M) :
    |dotIntegral univ (fun x => tensor (u x) (u x)) G -
      dotIntegral univ (fun x => tensor (v x) (v x)) G| ≤
      M * size (Metric.ball 0 R) 2 (u-v) *
        (size (Metric.ball 0 R) 2 u + size (Metric.ball 0 R) 2 v) := by
  have hd : MemLp (u - v) 2 (volume.restrict (Metric.ball 0 R)) := hu.sub hv
  have he : ∀ᵐ x ∂volume.restrict (Metric.ball (0 : Plane) R), ‖G x‖ ≤ M :=
    Filter.Eventually.of_forall hb
  rw [dotIntegral_on_ball hz, dotIntegral_on_ball hz,
    stress_pair_split hu hv hg hb]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (bounded_matrix_test hm hd hu he)
    (bounded_matrix_test hm hv hd he)).trans ?_
  exact le_of_eq (by ring)

end ExteriorFlow
