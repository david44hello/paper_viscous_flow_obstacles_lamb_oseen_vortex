-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.Fields

/-! # Concentration of mass and the alternative for centers -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

private theorem tendsto_of_nat_lower_bound (f : ℕ → ℝ)
    (hf : ∀ k : ℕ, (k : ℝ) ≤ f k) :
    Tendsto f atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt b
  refine eventually_atTop.2 ⟨n, ?_⟩
  intro k hk
  have hnk : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  exact hn.le.trans (hnk.trans (hf k))

theorem concentrated_sequence {w : ℝ → ℝ} {m : ℝ → Plane → ℝ} {C : ℝ}
    (hc : 0 < C) (hw : ∀ t ≥ 1, 0 ≤ w t)
    (hl : ∀ t ≥ 1, ∀ B : ℝ, 0 < B → (∀ x, m t x ≤ B) → w t ^ 4 ≤ C * B)
    (hf : ¬ Tendsto w atTop (𝓝 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ (t : ℕ → ℝ) (x : ℕ → Plane),
      Tendsto t atTop atTop ∧ (∀ k, 1 ≤ t k) ∧ (∀ k, δ ≤ m (t k) (x k)) := by
  have hfar : ∃ ε : ℝ, 0 < ε ∧
      ∀ a : ℝ, ∃ t : ℝ, a ≤ t ∧ ε ≤ dist (w t) 0 := by
    by_contra! h
    apply hf
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    obtain ⟨a, ha⟩ := h ε hε
    exact eventually_atTop.2 ⟨a, ha⟩
  obtain ⟨ε, hε, hlarge⟩ := hfar
  let δ : ℝ := ε ^ 4 / (2 * C)
  have hδ : 0 < δ := by
    dsimp [δ]
    positivity
  have hsmall : C * δ < ε ^ 4 := by
    have heq : δ * (2 * C) = ε ^ 4 :=
      div_mul_cancel₀ _ (by positivity)
    linarith only [heq, mul_pos hc hδ]
  have hchoice : ∀ k : ℕ, ∃ t : ℝ, ∃ x : Plane,
      (k : ℝ) ≤ t ∧ 1 ≤ t ∧ δ ≤ m t x := by
    intro k
    obtain ⟨t, ht, hdist⟩ := hlarge (max (k : ℝ) 1)
    obtain ⟨hk, h1⟩ := max_le_iff.mp ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hw t h1)] at hdist
    have hx : ∃ x : Plane, δ ≤ m t x := by
      by_contra! h
      have hu := hl t h1 δ hδ (fun x => (h x).le)
      have hpow : ε ^ 4 ≤ w t ^ 4 :=
        pow_le_pow_left₀ hε.le hdist 4
      exact (not_le_of_gt hsmall) (hpow.trans hu)
    obtain ⟨x, hx⟩ := hx
    exact ⟨t, x, hk, h1, hx⟩
  choose t x htx using hchoice
  refine ⟨δ, hδ, t, x, ?_, fun k => (htx k).2.1, fun k => (htx k).2.2⟩
  exact tendsto_of_nat_lower_bound t (fun k => (htx k).1)

theorem centers (x : ℕ → Plane) :
    (∃ R : ℝ, 0 < R ∧ ∀ k, ‖x k‖ ≤ R) ∨
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun k => ‖x (σ k)‖) atTop atTop := by
  by_cases hb : ∃ R : ℝ, 0 < R ∧ ∀ k, ‖x k‖ ≤ R
  · exact Or.inl hb
  right
  have hnext : ∀ n : ℕ, ∃ j : ℕ, n < j ∧ (n : ℝ) ≤ ‖x j‖ := by
    intro n
    obtain ⟨B, hB⟩ :=
      ((Set.finite_Iic n).image (fun i : ℕ => ‖x i‖)).bddAbove
    have hprefix : ∀ i ≤ n, ‖x i‖ ≤ B := by
      intro i hi
      exact hB ⟨i, hi, rfl⟩
    by_contra! h
    apply hb
    refine ⟨max 1 (max B (n : ℝ)),
      lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
    intro j
    apply le_trans _ (le_max_right _ _)
    rcases le_or_gt j n with hj | hj
    · exact (hprefix j hj).trans (le_max_left _ _)
    · exact (h j hj).le.trans (le_max_right _ _)
  choose f hf using hnext
  let u : ℕ → ℕ := Nat.rec (motive := fun _ => ℕ) 0 (fun _ j => f j)
  have hu : StrictMono u := by
    apply strictMono_nat_of_lt_succ
    intro k
    exact (hf (u k)).1
  refine ⟨fun k => u (k + 1), ?_, ?_⟩
  · intro i j hij
    exact hu (Nat.succ_lt_succ hij)
  · apply tendsto_of_nat_lower_bound
    intro k
    have hk : k ≤ u k := hu.id_le k
    refine le_trans ?_ (hf (u k)).2
    exact_mod_cast hk

end ExteriorFlow
