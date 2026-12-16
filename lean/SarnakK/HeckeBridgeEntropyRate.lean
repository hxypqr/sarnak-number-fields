module

public import SarnakK.HeckeBridgeEntropy
public import SarnakK.TowerThreshold
public import SarnakK.TowerCutoffs

/-!
# The dyadic entropy condition with varying polynomial exponents
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Test" => (𝓞 K → ℂ)

open RecordFit

theorem log_eighth :
    ∀ᶠ x : ℝ in atTop, (Real.log x)^8 ≤ x := by
  have h := (isLittleO_log_rpow_rpow_atTop 8 (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h,eventually_gt_atTop (1 : ℝ)] with x hx hx'
  have hp := zero_lt_one.trans hx'
  simpa only [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,Real.rpow_one,
    Real.norm_of_nonneg (pow_nonneg (Real.log_pos hx').le 8),
    Real.norm_of_nonneg hp.le,one_mul] using hx

theorem scaled_log_fourth_rate {c : ℕ → ℝ} (hc : RealTowerBound c) (hp : ∀ m, 0 ≤ c m) :
    TowerEventually (fun m h => (c m * Real.log h)^4 ≤ (h:ℝ)) := by
  apply ((TowerEventually.index (hc.pow hp 8)).and (TowerEventually.of_fixed
    (tendsto_natCast_atTop_atTop.eventually log_eighth))).mono
  intro m h hi
  have hb : ((c m * Real.log h)^4)^2 ≤ (h:ℝ)^2 := by
    rw [← pow_mul,mul_pow,sq (h:ℝ)]
    exact mul_le_mul hi.1 hi.2 (by positivity) (by positivity)
  exact le_of_sq_le_sq hb (by positivity)

theorem band_entropy_rate {a ε : ℕ → ℝ} {k : ℕ → ℕ} (ha : ∀ m, 0 < a m)
    (he : ∀ m, 0 < ε m) (ha' : RealTowerBound a)
    (he' : RealTowerBound (fun m => (ε m)⁻¹)) (hk : TowerBound k) :
    TowerEventually (fun m h => ∀ b : ℕ, (b+1)^4 ≤ h →
      ∀ d : ℕ, 1 ≤ d → ∀ (J : Type) [Fintype J] [Nonempty J], Fintype.card J ≤ h^(k m) →
      Real.log (2*(Fintype.card (J×J) : ℝ)) * (a m*((b:ℝ)+1))^3 ≤
        bandAllowance (ε m) * (h:ℝ)^d) := by
  let A (m) : ℝ := 1 + 2*k m
  let u (m) := bandAllowance (ε m)
  let c (m) := A m * (a m)^3 / u m
  have hu (m) : 0 < u m := bandAllowance_pos (he m)
  have hc (m) : 0 < c m := by have := ha m; have := hu m; unfold c A; positivity
  have hu' : RealTowerBound (fun m => (u m)⁻¹) :=
    (((RealTowerBound.const (1:ℝ)⁻¹).inv_min he').inv_power
      (fun m => (lt_min zero_lt_one (he m)).le) 4).inv_quotient
        (.const 32768) (fun _ => by norm_num)
  have hA : RealTowerBound A :=
    (RealTowerBound.const 1).add ((RealTowerBound.const 2).mul hk.real (fun _ => Nat.cast_nonneg _))
  have hc' : RealTowerBound c :=
    (hA.mul (ha'.pow (fun m => (ha m).le) 3)
      (fun m => pow_nonneg (ha m).le _)).div hu' (fun m => (hu m).le)
  apply ((scaled_log_fourth_rate hc' (fun m => (hc m).le)).and
    (TowerEventually.of_fixed (eventually_ge_atTop 2))).mono
  intro m h hi b hb d hd J _ _ hJ
  obtain ⟨hlog,hh⟩ := hi
  have ha := ha m
  have hu := hu m
  have hx : (2:ℝ) ≤ h := by exact_mod_cast hh
  have hx' : (1:ℝ) ≤ h := by linarith
  have hp := zero_lt_one.trans_le hx'
  let M := max ((b:ℝ)+1) (c m*Real.log h)
  have hM : M^4 ≤ (h:ℝ) := by
    unfold M
    rcases le_total ((b:ℝ)+1) (c m*Real.log h) with h'|h'
    · rw [max_eq_right h']; exact hlog
    · rw [max_eq_left h']; exact_mod_cast hb
  have hm : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hcard : Real.log (2*(Fintype.card (J×J) : ℝ)) ≤ A m * Real.log h := by
    rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by norm_num) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have h₁ := Real.log_le_log (show 0 < (Fintype.card J : ℝ) by positivity)
      (show (Fintype.card J : ℝ) ≤ (h : ℝ)^(k m) by exact_mod_cast hJ)
    rw [Real.log_pow] at h₁
    unfold A
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hx,h₁]
  calc
    _ ≤ (A m*Real.log h) * (a m*M)^3 := by
      refine mul_le_mul hcard (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le) _) (by positivity) ?_
      exact mul_nonneg (by unfold A; positivity) (Real.log_nonneg hx')
    _ = u m * ((c m*Real.log h) * M^3) := by unfold c; field_simp
    _ ≤ u m * (M*M^3) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hu.le
    _ = u m * M^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hM.trans (by
      simpa only [pow_one] using pow_le_pow_right₀ hx' hd)) hu.le

end SarnakK.Hecke
