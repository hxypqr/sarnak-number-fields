module

public import SarnakK.RaisingBridgeTolerance

/-!
# Choosing the information threshold

Write x for the dyadic index plus one and N for the prime volume.
At entropy O(x²) the choice x⁴/N makes both conditioning losses
small. The argument is uniform over the lower side and grid scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Real Filter

variable {x N J T F A w Z : ℝ}

theorem balance_bounds (hx : 1 ≤ x) (hN : x^7 ≤ N)
    (hJ : 0 ≤ J) (hT : 0 ≤ T) (hF : 0 ≤ F) (hw : 0 ≤ w)
    (hA : 0 ≤ A) (hw' : w ≤ J*x/N) (hA' : A ≤ T*N/x^7) (hZ : Z ≤ F*x^2)
    (L : ℝ) :
    w ≤ J/x ∧ w*A ≤ J*T ∧
    4 * (w * (log L + Z / (x^4/N))) ≤ 4*J*(|log L|+F)/x ∧
    2 * A * (x^4/N * Z) ≤ 2*T*F/x := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hn : 0 < N := lt_of_lt_of_le (by positivity) hN
  have hw₁ : w ≤ J/x := by
    refine hw'.trans ?_
    rw [div_le_div_iff₀ hn hx',mul_assoc,← sq]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hx (by decide : 2 ≤ 7)).trans hN) hJ
  refine ⟨hw₁,?_,?_,?_⟩
  · refine (mul_le_mul hw' hA' hA (by positivity)).trans ?_
    rw [div_mul_div_comm,mul_mul_mul_comm,mul_comm x N,div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_self_pow₀ hx (by decide : 7 ≠ 0)) hn.le) (by positivity)
  · have h₁ := (mul_le_mul_of_nonneg_left (le_abs_self (log L)) hw).trans
      (mul_le_mul_of_nonneg_right hw₁ (abs_nonneg _))
    have h₂ := (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hZ (show 0 ≤ x^4/N by positivity)) hw).trans
      (mul_le_mul_of_nonneg_right hw' (by positivity))
    rw [mul_add w]
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
    field_simp
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ
      (show 0 ≤ x^4/N by positivity)) (show 0 ≤ 2*A by positivity)).trans ?_
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA' (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans_eq ?_
    field_simp

theorem sampling_balance {S C L J T F K ε : ℝ}
    (hC : 0 ≤ C) (hL : 0 < L) (hJ : 0 ≤ J)
    (hT : 0 ≤ T) (hF : 0 ≤ F) (he : 0 < ε) (H M : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ {N A Z n s δ B : ℝ}, x^7 ≤ N → 0 ≤ A →
    A ≤ T*N/x^7 → Z ≤ F*x^2 → 0 ≤ n → 2/n ≤ J*x/N →
    0 ≤ s → s ≤ S → δ * s * B^2 ≤ K/x →
    samplingBudget s δ B H M A C L (2/n) (x^4/N) Z n ε := by
  let Q := L * (C^2 + J*T*C)
  let g := S * H^2 * max C 1
  obtain ⟨b,hb,h₁,h₂⟩ := sampling_tolerance he C Q g
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop ((2*K+J*(H*M)^2)/b),
    eventually_ge_atTop (4*J*(|log L|+F)/b),eventually_ge_atTop (2*T*F/b)] with x hx hz hd hp
  intro N A Z n s δ B hN hA hA' hZ hn hw hs hs' hK
  have hx' : 0 < x := zero_lt_one.trans_le hx
  obtain ⟨hw',hq,hd',hp'⟩ := balance_bounds hx hN hJ hT hF
    (show 0 ≤ 2/n by positivity) hA hw hA' hZ L
  have h (y : ℝ) (hy : y/b ≤ x) : y/x ≤ b := by
    rw [div_le_iff₀ hx',mul_comm]
    exact (div_le_iff₀ hb).mp hy
  refine sampling_of_small hs hC hb (by unfold Q; positivity) h₁ h₂ ?_ ?_ ?_
    (hd'.trans (h _ hd)) (hp'.trans (h _ hp))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs' (sq_nonneg _))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_right hq hC) _) hL.le
  refine (add_le_add (mul_le_mul_of_nonneg_left hK (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_right hw' (sq_nonneg (H*M)))).trans ?_
  exact (show 2*(K/x)+J/x*(H*M)^2 = (2*K+J*(H*M)^2)/x by ring).trans_le (h _ hz)

end SarnakK.PrimeTransfer
