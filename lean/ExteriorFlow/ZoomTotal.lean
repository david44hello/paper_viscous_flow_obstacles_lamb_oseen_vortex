-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.LocalNormLimit
public import ExteriorFlow.PhysicalLimit
public import ExteriorFlow.PhysicalBound
public import ExteriorFlow.VortexZoom
public import ExteriorFlow.SmoothVortex

/-! # Local convergence and bounds for the full rescaled velocity -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

variable {Ω : Region} {χ : Plane → ℝ} {α β : ℝ} {v V : PathField}
    {T : ℕ → ℝ} {z : ℕ → Plane}

theorem add_size_two {E : Type} [NormedAddCommGroup E]
    {f g : Plane → E} (hf : MemLp f 2 (volume.restrict Ω)) :
    size Ω 2 (f+g) ≤ size Ω 2 f + size Ω 2 g := by
  unfold size
  rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
  exact lpNorm_add_le hf (by norm_num)

theorem size_le_full {E : Type} [NormedAddCommGroup E] {f : Plane → E}
    (hf : MemLp f 2 (volume.restrict univ)) (D : Region) :
    size D 2 f ≤ size univ 2 f := by
  unfold size
  rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num, ← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hf.eLpNorm_ne_top
    (eLpNorm_mono_measure _ (Measure.restrict_mono (subset_univ _) le_rfl))

def zoomBackground (χ : Plane → ℝ) (α T : ℝ) (z : Plane) (t : ℝ) (x : Plane) :=
  α • (χ (stretch (Real.sqrt T) z x) • oseen (t + T⁻¹) (x+z))

theorem zoom_background_add (hχ : Cutoff Ω χ) {τ : ℝ} (hτ : 0 < τ)
    (w : Plane) (α : ℝ) (v : PathField) {r : ℝ} (hr : 0 < r) :
    rescaled Ω (velocity χ α v) τ w r = zoomBackground χ α τ w r + rescaled Ω v τ w r := by
  funext x
  rw [Pi.add_apply,zoomBackground,← vortex_zoom hχ hτ w x r hr]
  change Real.sqrt τ • Ω.indicator (α • truncated χ (τ*r) + v (τ*r)) (stretch _ w x) =
    α • (Real.sqrt τ • Ω.indicator (truncated χ (τ*r)) (stretch _ w x)) +
      Real.sqrt τ • Ω.indicator (v (τ*r)) (stretch _ w x)
  by_cases hx : stretch (Real.sqrt τ) w x ∈ Ω
  · simp only [indicator_of_mem hx, Pi.add_apply,Pi.smul_apply,smul_add]
    rw [smul_comm (Real.sqrt τ) α]
  · simp [indicator_of_notMem hx]

private theorem zoom_background_continuous (hχ : Cutoff Ω χ) {τ : ℝ} (hτ : 0 < τ)
    (w : Plane) (α : ℝ) {r : ℝ} (hr : 0 < r) :
    Continuous (zoomBackground χ α τ w r) := by
  have hc := (smooth_oseen (r + τ⁻¹) (by positivity)).continuous
  unfold zoomBackground stretch
  have h₁ : Continuous (fun x : Plane => x + w) := continuous_id.add continuous_const
  have h₂ : Continuous (fun x : Plane => Real.sqrt τ • (x + w)) := by fun_prop
  exact (continuous_const (y := α)).smul ((hχ.smooth.continuous.comp h₂).smul (hc.comp h₁))

private theorem zoom_background_bound (hχ : Cutoff Ω χ) {τ : ℝ} (hτ : 0 < τ)
    (w : Plane) (α : ℝ) {s r : ℝ} (hs : 0 < s) (hr : s ≤ r) (x : Plane) :
    ‖zoomBackground χ α τ w r x‖ ≤ |α| * (1 + 1 / (8 * Real.pi * s)) := by
  have hb := hχ.range (stretch (Real.sqrt τ) w x)
  rw [zoomBackground,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hb.1]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans
    (oseen_sup hs (hr.trans (le_add_of_nonneg_right (by positivity))) _)

theorem zoom_total_limit (hχ : Cutoff Ω χ) (hT : Zoom T) (hz : Frame α z β)
    (hl : LocalLimit Ω v T z V) {t : ℝ} (ht : 0 < t) {R : ℝ} (hR : 0 < R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      MemLp (rescaled Ω (velocity χ α v) (T k) (z k) t) 2 (volume.restrict (Metric.ball 0 R)) ∧
      size (Metric.ball 0 R) 2 (rescaled Ω (velocity χ α v) (T k) (z k) t -
        planeVelocity β V t) < ε := by
  have hpos (k : ℕ) : 0 < T k := zero_lt_one.trans_le (hT.2 k)
  have hc (k : ℕ) := zoom_background_continuous hχ (hpos k) (z k) α ht
  have hw : Continuous (β • oseen t) := continuous_const.smul (smooth_oseen _ ht).continuous
  have hd := dominated_local (R := R) hc hw
    (fun k => zoom_background_bound hχ (hpos k) (z k) α ht le_rfl)
    (vortex_frame hχ hT hz ht)
  have hfin : IsFiniteMeasure (volume.restrict (Metric.ball (0:Plane) R)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  intro ε hε
  have hK := half_pos hε
  filter_upwards [hd.eventually (gt_mem_nhds hK), hl.strong t ht t le_rfl R hR _ hK]
    with k hk hkr
  obtain ⟨hm,hs⟩ := hkr t ⟨le_rfl,le_rfl⟩
  have hb := zoom_background_bound hχ (hpos k) (z k) α ht le_rfl
  have h₁ : MemLp (zoomBackground χ α (T k) (z k) t) 2 (volume.restrict (Metric.ball 0 R)) :=
    MemLp.of_bound (hc k).aestronglyMeasurable _ (Eventually.of_forall hb)
  have h₂ : MemLp (β • oseen t) 2 (volume.restrict (Metric.ball 0 R)) :=
    MemLp.of_bound hw.aestronglyMeasurable (|β| * (1 + 1 / (8*Real.pi*t)))
      (Eventually.of_forall fun x => by
        rw [Pi.smul_apply,norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (oseen_sup ht le_rfl _) (abs_nonneg _))
  rw [zoom_background_add hχ (hpos k) _ _ _ ht]
  refine ⟨h₁.add hm,?_⟩
  rw [planeVelocity,add_sub_add_comm]
  exact (add_size_two (h₁.sub h₂)).trans_lt ((add_lt_add hk hs).trans_eq (add_halves ε))

theorem zoom_total_bound (hχ : Cutoff Ω χ) (hT : Zoom T) (hl : LocalLimit Ω v T z V)
    (α : ℝ) {s t : ℝ} (hs : 0 < s) (ht : s ≤ t) {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ k in atTop, ∀ r ∈ Icc s t,
      MemLp (rescaled Ω (velocity χ α v) (T k) (z k) r) 2 (volume.restrict (Metric.ball 0 R)) ∧
      size (Metric.ball 0 R) 2 (rescaled Ω (velocity χ α v) (T k) (z k) r) ≤ M := by
  obtain ⟨K,hK,hV⟩ := hl.bounded
  let B := |α| * (1 + 1 / (8 * Real.pi * s))
  let D := Metric.ball (0:Plane) R
  have hfin : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hB : MemLp (fun _ : Plane => B) 2 (volume.restrict D) := memLp_const B
  let M := size D 2 (fun _ : Plane => B)
  have hm : 0 ≤ M := size_nonneg _ _ _
  refine ⟨M+(1+K),by positivity,?_⟩
  filter_upwards [hl.strong s hs t ht _ hR _ zero_lt_one] with k hk
  intro r hr
  have ht' := hs.trans_le hr.1
  have htk := zero_lt_one.trans_le (hT.2 k)
  have hb := zoom_background_bound hχ htk (z k) α hs hr.1
  have h₁ : MemLp (zoomBackground χ α (T k) (z k) r) 2 (volume.restrict D) :=
    MemLp.of_bound (zoom_background_continuous hχ htk (z k) α ht').aestronglyMeasurable B
      (Eventually.of_forall hb)
  have h₁' : size D 2 (zoomBackground χ α (T k) (z k) r) ≤ M := by
    unfold M size
    rw [show ENNReal.ofReal (2:ℝ) = 2 by norm_num]
    exact lpNorm_mono_real hB hb
  obtain ⟨h₂,h₂'⟩ := hk r hr
  have hw := (hl.finite r ht').1
  have hw' := hw.mono_measure (Measure.restrict_mono (subset_univ D) le_rfl)
  have h₃ := (size_le_full hw D).trans ((le_add_of_nonneg_right
    (mul_nonneg (Real.sqrt_nonneg _) (size_nonneg _ _ _))).trans (hV r ht'))
  rw [zoom_background_add hχ htk _ _ _ ht']
  refine ⟨h₁.add h₂,(add_size_two h₁).trans (add_le_add h₁' ?_)⟩
  have h := (add_size_two (g := V r) (h₂.sub hw')).trans (add_le_add h₂'.le h₃)
  rwa [sub_add_cancel] at h

end ExteriorFlow
