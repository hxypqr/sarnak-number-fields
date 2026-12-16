module

public import SarnakK.SignBridgeLiftSeeds

/-!
# Averaged lower bound for large initial clusters
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

set_option maxHeartbeats 850000 in
theorem Frame.seed_average (h : Frame G χ R L W k J)
    {U : Finset V} {d : ℕ} {t Z σ : ℝ} (hj : 0 < J)
    (hc : colourCap χ d Finset.univ) (hp : 0 < (Fintype.card P:ℝ))
    (ht : 0 ≤ t) (h₁ : t/2*Z ≤ U.card) (h₂ : (Fintype.card V:ℝ) ≤ Z)
    (hs : 0 ≤ σ) (hsmall : W*J*σ ≤ t^3/32)
    (hd : (d:ℝ) ≤ t^3/32*Fintype.card P)
    (hg : ∀ x ∈ U, t/2*(Fintype.card P:ℝ)^2 ≤ (fan G x).card) :
    t^3/16*Z*Fintype.card P ≤ ∑ c : P, ((seeds R (σ*Fintype.card P) U c).card:ℝ) := by
  have hZ := (Nat.cast_nonneg _).trans h₂
  have hL := h.toSimple.walks_lower hc hp ht h₁
    ((Nat.cast_le.mpr (Finset.card_le_univ _)).trans h₂) hg
  let n : ℝ := Fintype.card P
  have h₃ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ Z*n^2)
  have h₄ := h.cold_bound hj (show 0 ≤ σ*n by unfold n; positivity) U
  have h₅ : ((cold G χ R (σ*n) U).card:ℝ) ≤ t^3/32*Z*n^3 := by
    refine h₄.trans ?_
    have hcost := mul_le_mul h₂ hsmall (by positivity) (by positivity)
    have ha := mul_le_mul_of_nonneg_right hcost (by positivity : 0 ≤ n^3)
    unfold n at *
    linarith only [ha]
  have h₆ := h.toSimple.warm_bound χ R (σ*n) U
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  unfold n at *
  linarith only [hL,h₃,h₅,h₆]

end SarnakK.SimLift
