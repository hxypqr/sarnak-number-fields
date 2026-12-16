module

public import SarnakK.SignBridgeRate
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Choosing a range of auxiliary exponents below the top scale

The lower exponent is the integer square root of the binary logarithm.
Even its cube beats the logarithm of any polynomial dictionary. Every
fixed multiple of the exponent still gives a subpower prime scale.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology

def bandIndex (P : ℕ) : ℕ := Nat.sqrt (Nat.log 2 P)

theorem bandIndex_large : Tendsto bandIndex atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [eventually_ge_atTop (2^(n^2))] with P h
  exact Nat.le_sqrt'.mpr (Nat.le_log_of_pow_le (by decide) h)

theorem bandIndex_lower {P : ℕ} (hp : 0 < P) :
    2 ^ (bandIndex P ^ 2) ≤ P :=
  (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (Nat.sqrt_le' (Nat.log 2 P))).trans
    (Nat.pow_log_le_self _ hp.ne')

theorem bandIndex_upper (P : ℕ) : P < 2 ^ ((bandIndex P + 1)^2) :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) P).trans_le
    (pow_le_pow_right₀ (by decide) (Nat.lt_succ_sqrt' (Nat.log 2 P)))

theorem bandIndex_subpower (a b r : ℕ) :
    ∀ᶠ P : ℕ in atTop, ((2 : ℝ) ^ (a * bandIndex P + b))^r ≤ P := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    bandIndex_large.eventually (eventually_ge_atTop (max 1 ((a+b)*r)))] with P hp h
  have h₁ := (le_max_left _ _).trans h
  have h₂ := (le_max_right _ _).trans h
  have hm : (a * bandIndex P + b)*r ≤ bandIndex P ^ 2 := by
    calc
      _ ≤ (a * bandIndex P + b * bandIndex P)*r :=
        Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h₁) _)
      _ = ((a+b)*r) * bandIndex P := by ring
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_right _ h₂
  rw [← pow_mul]
  exact_mod_cast (pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) hm).trans (bandIndex_lower hp)

theorem bandIndex_net {J : ℕ → ℕ} {k : ℕ}
    (hj : ∀ᶠ P in atTop, (J P : ℝ) ≤ (P : ℝ)^k) {d : ℝ} (hd : 0 < d) :
    ∀ᶠ P in atTop, (J P : ℝ) ≤ Real.exp (d * ((bandIndex P : ℝ)^3)) := by
  have hx : Tendsto (fun P => (bandIndex P : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp bandIndex_large
  filter_upwards [hj,hx.eventually (eventually_ge_atTop 1),
    hx.eventually (eventually_ge_atTop (4*(k : ℝ)*Real.log 2/d))] with P hJ h h'
  have hpow : (P : ℝ) ≤ 2 ^ ((bandIndex P+1)^2) := by exact_mod_cast (bandIndex_upper P).le
  refine hJ.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) hpow _).trans ?_)
  rw [← Real.log_le_iff_le_exp (by positivity)]
  rw [Real.log_pow,Real.log_pow,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  calc
    _ ≤ (k : ℝ) * (((2 * (bandIndex P : ℝ))^2) * Real.log 2) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (by linarith only [h]) _) hlog.le) (Nat.cast_nonneg _)
    _ = (4*(k:ℝ)*Real.log 2) * (bandIndex P : ℝ)^2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right ((div_le_iff₀ hd).mp h')
      (sq_nonneg (bandIndex P : ℝ))).trans_eq (by ring)

theorem bandIndex_rate {J : ℕ → ℕ} {k : ℕ} {η : ℕ → ℝ}
    (hj : ∀ᶠ P in atTop, (J P : ℝ) ≤ (P : ℝ)^k)
    (hm : Tendsto η atTop (𝓝 0)) :
    RemovalRate (fun P => bandIndex P ^ 3) J (fun _ => 1) η := by
  refine ⟨Eventually.of_forall (fun _ => le_rfl),?_,?_,?_⟩
  · simp only [one_pow,div_one]
    exact tendsto_natCast_atTop_atTop.comp
      ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp bandIndex_large)
  · intro d hd
    simpa only [Nat.cast_pow,one_pow,div_one] using bandIndex_net hj hd
  simpa only [one_mul] using hm

theorem dyadic_polynomial_count {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^3 ≤ c * (2 : ℝ)^n / Real.log ((2 : ℝ)^n) := by
  have hh := tendsto_pow_const_div_const_pow_of_one_lt 4 (show (1 : ℝ) < 2 by norm_num)
  have hl := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_order.mp hh).2 _ (div_pos hc hl)] with n hn h
  rw [Real.log_pow,le_div_iff₀ (by positivity)]
  exact (by ring : (n : ℝ)^3*((n : ℝ)*Real.log 2) =
    (n : ℝ)^4 * Real.log 2).trans_le ((div_le_div_iff₀ (by positivity) hl).mp h.le)

end SarnakK.OrdinaryLaw
