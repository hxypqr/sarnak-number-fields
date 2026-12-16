module

public import SarnakK.HeckeBridgeRate
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A degree-independent entropy allowance for two sampled bands
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open Filter Topology

theorem scaled_log_fourth {c : ℝ} (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, (c * Real.log x)^4 ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop 4 (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < (c^4)⁻¹ by positivity)
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with x hx hx'
  have hp := zero_lt_one.trans hx'
  simp only [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,Real.rpow_one,
    Real.norm_of_nonneg (pow_nonneg (Real.log_pos hx').le 4),
    Real.norm_of_nonneg hp.le] at hx
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ c^4)).trans_eq
    (mul_inv_cancel_left₀ (by positivity) _)

theorem polynomial_band_entropy {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (k : ℕ) :
    ∀ᶠ h : ℕ in atTop, ∀ b : ℕ, (b+1)^4 ≤ h →
      ∀ d : ℕ, 1 ≤ d → ∀ (J : Type) [Fintype J] [Nonempty J], Fintype.card J ≤ h^k →
      Real.log (2*(Fintype.card (J×J) : ℝ)) * (a*((b:ℝ)+1))^3 ≤
        bandAllowance ε * (h : ℝ)^d := by
  let A : ℝ := 1 + 2*k
  let u := bandAllowance ε
  let c := A * a^3 / u
  have hu : 0 < u := bandAllowance_pos hε
  have hc : 0 < c := by unfold c A; positivity
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (scaled_log_fourth hc),
    eventually_ge_atTop (2 : ℕ)] with h hlog hh
  intro b hb d hd J _ _ hJ
  have hx : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hx' : (1:ℝ) ≤ h := by linarith
  have hp := zero_lt_one.trans_le hx'
  let M := max ((b:ℝ)+1) (c*Real.log h)
  have hM : M^4 ≤ (h:ℝ) := by
    unfold M
    rcases le_total ((b:ℝ)+1) (c*Real.log h) with h'|h'
    · rw [max_eq_right h']; exact hlog
    · rw [max_eq_left h']; exact_mod_cast hb
  have hm : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hcard : Real.log (2*(Fintype.card (J×J) : ℝ)) ≤ A * Real.log h := by
    rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have h₁ := Real.log_le_log (show 0 < (Fintype.card J : ℝ) by positivity)
      (show (Fintype.card J : ℝ) ≤ (h : ℝ)^k by exact_mod_cast hJ)
    rw [Real.log_pow] at h₁
    unfold A
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hx,h₁]
  calc
    _ ≤ (A*Real.log h) * (a*M)^3 := by
      refine mul_le_mul hcard (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le) _) (by positivity) ?_
      exact mul_nonneg (by unfold A; positivity) (Real.log_nonneg hx')
    _ = u * ((c*Real.log h) * M^3) := by unfold c; field_simp
    _ ≤ u * (M*M^3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hu.le
    _ = u * M^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hx' hd)) hu.le

end SarnakK.RecordFit
