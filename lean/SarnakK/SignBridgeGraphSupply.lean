module

public import SarnakK.RaisingBridgeGraphRate
public import SarnakK.RaisingBridgeMarkRoom

/-!
# Exponential supply of marks at the secondary scale
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

theorem many_secondary (A : BallSupply K) :
    ∀ᶠ u : ℕ in atTop, ∀ i : ℕ, 2*i ≤ u → (2^i:ℕ) ≤ (A.T (2^u)).card := by
  obtain ⟨c,hc,ht⟩ := A.dyadic_lower
  have hp : 0 < c * (3/4) := by positivity
  filter_upwards [ht,A.cell_card_growth hc (c*(3/4))⁻¹ 1] with u hu h
  have hcell : A.Cell u A.r c (A.T (2^u)) :=
    ⟨Finset.Subset.refl _,hu.1,hu.2,1,Metric.mem_ball_self A.pos,
      fun p hp => Metric.mem_ball.mp ((A.full _ p).mp hp).2.2⟩
  have h₁ := (inv_mul_le_iff₀ hp).mp (h _ _ hcell)
  rw [pow_one] at h₁
  have h₂ : ((2:ℝ)^dK)^u ≤ ((A.T (2^u)).card : ℝ)^2 := by
    apply le_of_mul_le_mul_left _ hp
    refine hcell.card_lower.trans ((mul_le_mul_of_nonneg_left h₁
      (Nat.cast_nonneg _)).trans_eq ?_)
    ring
  intro i hi
  have hr : ((2:ℝ)^i)^2 ≤ ((A.T (2^u)).card : ℝ)^2 := by
    rw [← pow_mul,mul_comm i]
    exact (pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℝ)) hi).trans
      ((pow_le_pow_left₀ (by norm_num) (le_self_pow₀ (by norm_num : 1 ≤ (2:ℝ))
        (Module.finrank_pos.ne' : dK ≠ 0)) u).trans h₂)
  have h' := le_of_sq_le_sq hr (by positivity)
  exact_mod_cast h'

theorem two_primary_le {a b B J i u H : ℕ} {X : ℝ}
    (h : MarkedWindow a b B J i u H X) (hb : 1 < b) (hx : 1 < Real.log X) :
    2*i ≤ u := by
  apply (pow_le_pow_iff_right₀ (by norm_num : 1 < (2:ℝ))).mp
  rw [mul_comm,pow_mul]
  exact h.small_upper.trans ((le_self_pow₀ hx.le (by omega : b ≠ 0)).trans h.large_lower)

end SarnakK.PrimeTransfer.MarkGraph
