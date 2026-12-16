module

public import SarnakK.TowerCutoffs
public import SarnakK.TowerThreshold
public import SarnakK.RaisingBridgeTolerance

/-!
# Effective sampling accuracy from a fourth power
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators


open Real

theorem sqrt_weak_bound {x : ℝ} (hx : 0 ≤ x) : √x ≤ 1+x := by
  rw [sqrt_le_iff]
  exact ⟨by positivity,by nlinarith [sq_nonneg x]⟩

theorem loss_fourth {u C Q : ℝ} (h : 0 ≤ u) (hu : u ≤ 1) (hc : 0 ≤ C) :
    envelopeLoss C Q (u^4) ≤ u*(1+2*√Q+2*C+√(√Q+C)) := by
  have hh : u^2 ≤ u := by rw [sq]; exact mul_le_of_le_one_right h hu
  unfold envelopeLoss
  rw [show u^4 = (u^2)^2 by ring,Real.sqrt_sq (sq_nonneg u),
    Real.sqrt_mul (sq_nonneg u),Real.sqrt_sq h,Real.sqrt_mul' _ (sq_nonneg _),
    Real.sqrt_sq (sq_nonneg u)]
  linarith only [h,mul_le_mul_of_nonneg_left hh hc,
    mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg (√Q+C))]

variable {ε Q g : ℕ → ℝ}

set_option maxHeartbeats 800000 in
theorem tolerance_rate {C : ℝ} (hc : 0 ≤ C) (hq : ∀ m, 0 ≤ Q m)
    (hg : ∀ m, 0 ≤ g m) (he : ∀ m, 0 < ε m)
    (hQ : RealTowerBound Q) (hG : RealTowerBound g)
    (hE : RealTowerBound (fun m => (ε m)⁻¹)) :
    ∃ b : ℕ → ℝ, (∀ m, 0 < b m) ∧ RealTowerBound (fun m => (b m)⁻¹) ∧
      ∀ m, b m + g m * √(b m) ≤ ε m ∧
        b m + g m * envelopeLoss C (Q m) (b m) ≤ ε m := by
  let D (m : ℕ) := 1+2*√(Q m)+2*C+√(√(Q m)+C)
  have hD (m) : 1 ≤ D m := by
    unfold D
    linarith [Real.sqrt_nonneg (Q m),Real.sqrt_nonneg (√(Q m)+C)]
  have hs : RealTowerBound (fun m => √(Q m)) :=
    ((RealTowerBound.const 1).add hQ).mono fun m => sqrt_weak_bound (hq m)
  have hs' : RealTowerBound (fun m => √(√(Q m)+C)) :=
    ((RealTowerBound.const 1).add (hs.add (.const C))).mono fun m =>
      sqrt_weak_bound (by positivity)
  have hD' : RealTowerBound D :=
    (((RealTowerBound.const 1).add ((RealTowerBound.const 2).mul hs
      (fun m => Real.sqrt_nonneg _))).add (.const (2*C))).add hs'
  let u (m : ℕ) := min 1 (ε m / (1+g m * D m))
  have hp (m) : 0 < 1+g m*D m := by
    have := hg m
    have := zero_lt_one.trans_le (hD m)
    positivity
  have ht (m) : 0 < u m := lt_min zero_lt_one (div_pos (he m) (hp m))
  have hu : RealTowerBound (fun m => (u m)⁻¹) :=
    (RealTowerBound.const (1:ℝ)⁻¹).inv_min
      (hE.inv_quotient ((RealTowerBound.const 1).add (hG.mul hD'
        (fun m => zero_le_one.trans (hD m)))) (fun m => (hp m).le))
  refine ⟨fun m => u m^4,fun m => pow_pos (ht m) 4,hu.inv_power (fun m => (ht m).le) 4,?_⟩
  intro m
  have h := (ht m).le
  have h₁ : u m ≤ 1 := min_le_left _ _
  have h₂ : u m^2 ≤ u m := by rw [sq]; exact mul_le_of_le_one_right h h₁
  have h₃ : u m^4 ≤ u m := by
    rw [show u m^4 = (u m^2)^2 by ring]
    exact (pow_le_pow_left₀ (by positivity) h₂ 2).trans h₂
  have h₄ : u m + g m * (u m * D m) ≤ ε m := by
    have := (le_div_iff₀ (hp m)).mp (show u m ≤ ε m / (1+g m * D m) from min_le_right _ _)
    linarith only [this]
  refine ⟨(add_le_add h₃ (mul_le_mul_of_nonneg_left ?_ (hg m))).trans h₄,
    (add_le_add h₃ (mul_le_mul_of_nonneg_left (loss_fourth h h₁ hc) (hg m))).trans h₄⟩
  change √(u m ^ 4) ≤ u m * D m
  rw [show u m^4 = (u m^2)^2 by ring,Real.sqrt_sq (sq_nonneg _)]
  exact h₂.trans (le_mul_of_one_le_right h (hD m))

end SarnakK.PrimeTransfer
