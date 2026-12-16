module

public import SarnakK.SignBridgeRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Polynomial nets and a subpower row bound

A degree-one prime count already suffices. Enlarging the row bound
to at least log X gives a single parameter tending to infinity. Its
fifth power is eventually at most X, so the effective number of prime
labels after the cubic loss still tends to infinity.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology

theorem RemovalRate.of_polynomial {N J : ℕ → ℕ} {B η X : ℕ → ℝ}
    {c : ℝ} {k : ℕ} (hc : 0 < c) (hx : Tendsto X atTop atTop)
    (hn : ∀ᶠ n in atTop, c * X n / Real.log (X n) ≤ N n)
    (hb : ∀ᶠ n in atTop, 1 ≤ B n ∧ (B n)^5 ≤ X n)
    (hj : ∀ᶠ n in atTop, 0 < J n ∧ (J n : ℝ) ≤ (X n)^k)
    (hm : ∀ᶠ n in atTop, 0 ≤ η n ∧ η n * X n ≤ 1) :
    RemovalRate N J B η := by
  let S n := max (B n) (Real.log (X n))
  have hs : Tendsto S atTop atTop :=
    tendsto_atTop_mono (fun n => le_max_right _ _) (Real.tendsto_log_atTop.comp hx)
  have hlog : ∀ᶠ n in atTop, (Real.log (X n))^5 ≤ X n := by
    have h := (isLittleO_log_rpow_rpow_atTop 5 (show (0 : ℝ) < 1 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hx.eventually h,hx.eventually (eventually_gt_atTop 1)] with n hn' hX
    have hX' := zero_lt_one.trans hX
    simpa only [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,
      Real.rpow_one,Real.norm_of_nonneg (pow_nonneg (Real.log_pos hX).le 5),
      Real.norm_of_nonneg hX'.le,one_mul] using hn'
  have hbound : ∀ᶠ n in atTop,
      1 ≤ B n ∧ B n ≤ S n ∧ (S n)^5 ≤ X n ∧ c*(S n)^4 ≤ N n := by
    filter_upwards [hb,hn,hlog,hx.eventually (eventually_gt_atTop 1)] with n h₁ h₂ h₃ hX
    have h₄ : (S n)^5 ≤ X n := by
      unfold S
      rcases le_total (B n) (Real.log (X n)) with h|h
      · rw [max_eq_right h]; exact h₃
      · rw [max_eq_left h]; exact h₁.2
    refine ⟨h₁.1,le_max_left _ _,h₄,le_trans ((le_div_iff₀ (Real.log_pos hX)).mpr ?_) h₂⟩
    calc
      _ ≤ c*(S n)^4*S n := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
      _ = c*(S n)^5 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₄ hc.le
  refine ⟨hb.mono (fun n h => h.1),?_,?_,?_⟩
  · refine tendsto_atTop_mono' _ ?_ (hs.const_mul_atTop hc)
    filter_upwards [hbound] with n h
    have hB := zero_lt_one.trans_le h.1
    have hS := hB.trans_le h.2.1
    rw [le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB.le h.2.1 3)
      (mul_nonneg hc.le hS.le)).trans ?_
    exact (by ring : c * S n * S n ^ 3 = c * S n ^ 4).trans_le h.2.2.2
  · intro d hd
    filter_upwards [hbound,hj,hs.eventually (eventually_ge_atTop ((k : ℝ)/(d*c))),
      hx.eventually (eventually_gt_atTop 1)] with n h hJ hK hX
    have hB := zero_lt_one.trans_le h.1
    have hS := hB.trans_le h.2.1
    rw [← Real.log_le_iff_le_exp (Nat.cast_pos.mpr hJ.1)]
    refine (Real.log_le_log (Nat.cast_pos.mpr hJ.1) hJ.2).trans ?_
    rw [Real.log_pow,le_div_iff₀ (by positivity)]
    calc
      _ ≤ (S n * (d*c)) * S n * (S n)^2 := by
        exact mul_le_mul (mul_le_mul ((div_le_iff₀ (mul_pos hd hc)).mp hK)
          (le_max_right _ _) (Real.log_pos hX).le (by positivity))
          (pow_le_pow_left₀ hB.le h.2.1 2) (by positivity) (by positivity)
      _ = d*(c*(S n)^4) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h.2.2.2 hd.le
  · refine squeeze_zero' ?_ ?_ hs.inv_tendsto_atTop
    · filter_upwards [hb,hm] with n h h'
      exact mul_nonneg (zero_le_one.trans h.1) h'.1
    filter_upwards [hbound,hm] with n h h'
    have hS := h.1.trans h.2.1
    change B n * η n ≤ (S n)⁻¹
    rw [← one_div,le_div_iff₀ (zero_lt_one.trans_le hS)]
    have h₂ : B n * S n ≤ X n := by
      refine (mul_le_mul_of_nonneg_right h.2.1 (zero_le_one.trans hS)).trans ?_
      rw [← sq]
      exact (pow_le_pow_right₀ hS (by decide : 2 ≤ 5)).trans h.2.2.1
    rw [mul_comm (B n),mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂ h'.1).trans h'.2

end SarnakK.OrdinaryLaw
