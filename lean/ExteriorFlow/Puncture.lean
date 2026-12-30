-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import ExteriorFlow.PointSupport
public import ExteriorFlow.PointSize
public import ExteriorFlow.PointNorm
public import ExteriorFlow.BumpExist
public import ExteriorFlow.PointWeak
public import ExteriorFlow.FreezeGradient

/-! # Removing a point with uniformly bounded gradient cost -/

@[expose] public section

open MeasureTheory Set Filter Topology
noncomputable section
namespace ExteriorFlow

theorem point_tests (hp : StreamPotential) : PointTests := by
  obtain ⟨η,hη⟩ := bump_exists
  intro ψ hψ
  obtain ⟨Φ,hΦ,rfl⟩ := hp _ hψ
  obtain ⟨C,hC,hsize⟩ := point_size hη hΦ
  have hk (n : ℕ) : 1 ≤ smallScale n := by unfold smallScale; simp
  let E := fun n => pointError η Φ (smallScale n)
  refine ⟨fun n => perpTest Φ - E n, fun n => (point_support hη hΦ (hk n)).1,
    3 * Real.sqrt Real.pi * C, by positivity, ?_⟩
  intro n
  have hn := hk n
  have hs := hsize _ hn
  have hpos := zero_lt_one.trans_le hn
  obtain ⟨_,he,hz⟩ := point_support hη hΦ hn
  have hm : MemLp (E n) 2 volume := he.1.continuous.memLp_of_hasCompactSupport he.2.1
  have hj : MemLp (jac (E n)) 2 volume :=
    (continuous_jac he.1).memLp_of_hasCompactSupport (compact_jac he.2.1)
  have huv : perpTest Φ - E n - perpTest Φ = -E n := by abel
  have huv' : jac (perpTest Φ - E n) - jac (perpTest Φ) = -jac (E n) := by
    rw [jac_sub hψ.1 he.1]
    abel
  refine ⟨?_,?_,?_⟩
  · rw [huv']
    have h := small_disk_norm hn (mul_pos hC hpos).le hj (fun x hx => (hz x hx).2)
      (fun x hx => (hs x hx).2)
    rw [← mul_assoc, mul_div_cancel_right₀ _ hpos.ne'] at h
    simpa only [size,lpNorm_neg] using h
  · rw [huv]
    have h := small_disk_norm hn hC.le hm (fun x hx => (hz x hx).1)
      (fun x hx => (hs x hx).1)
    simpa only [size,lpNorm_neg] using h
  · intro x hx
    have h₁ : E n x = 0 := (hz x hx).1
    have h₂ : jac (E n) x = 0 := (hz x hx).2
    change (perpTest Φ - E n) x = perpTest Φ x ∧ jac (perpTest Φ - E n) x = jac (perpTest Φ) x
    constructor
    · rw [Pi.sub_apply,h₁,sub_zero]
    · rw [jac_sub (g := E n) hψ.1 he.1,Pi.sub_apply,h₂,sub_zero]

end ExteriorFlow
