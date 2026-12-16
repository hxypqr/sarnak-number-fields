module

public import SarnakK.HeckeBridgeCalibration

/-!
# Growth of the explicit descent parameters

A pullback cost exponential in a fixed power of the inverse bias is
permitted. The number of energy steps, and the reciprocal of the new
bias, then fit the iteration envelope.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped Classical

variable {δ M T c : ℝ} {n m a : ℕ}

theorem jumpCount_bound (hM : 0 < M) (hT : 0 ≤ T)
    (hn : 64 ≤ n) (h₁ : M ≤ n) (h₂ : T ≤ n) (hδ : 0 < δ) (h₃ : δ⁻¹ ≤ n) :
    jumpCount δ M T ≤ n^6 := by
  have h : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have hx : 1 ≤ (n:ℝ) := by linarith
  have hn' : 32 ≤ (n:ℝ) := by linarith
  have hc : (jumpCount δ M T : ℝ) ≤ (n:ℝ)^6 := by
    refine (jumpCount_le hM hT).trans ?_
    calc
      _ ≤ (n:ℝ)*n*n*(n:ℝ)^2 + 1 := by gcongr
      _ = (n:ℝ)^5 + 1 := by ring
      _ ≤ (n:ℝ)^5 + (n:ℝ)^5 := by gcongr; exact one_le_pow₀ hx
      _ ≤ (n:ℝ)^6 := by
        rw [← mul_two,pow_succ (n:ℝ) 5]
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact_mod_cast hc

theorem jumpDenom_bound (hM : 0 < M) (hn : 64 ≤ n) (h₁ : M ≤ n)
    (hδ : 0 < δ) (h₃ : δ⁻¹ ≤ n) (hm : m ≤ n^6) :
    jumpDenom δ M m ≤ (n:ℝ)^9 := by
  have h : 64 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₄ : 4 ≤ (n:ℝ) := by linarith
  have h₅ : 12 ≤ (n:ℝ) := by linarith
  have hx : 1 ≤ (n:ℝ) := by linarith
  have hm' : (m:ℝ) ≤ (n:ℝ)^6 := by exact_mod_cast hm
  unfold jumpDenom
  calc
    _ ≤ 1 + (n:ℝ)*n + (n:ℝ)*n*(n:ℝ)^2 + (n:ℝ)*(n:ℝ)^6*n := by gcongr
    _ = 1 + (n:ℝ)^2 + (n:ℝ)^4 + (n:ℝ)^8 := by ring
    _ ≤ (n:ℝ)^8 + (n:ℝ)^8 + (n:ℝ)^8 + (n:ℝ)^8 :=
      add_le_add (add_le_add (add_le_add (one_le_pow₀ hx)
        (pow_le_pow_right₀ hx (by decide))) (pow_le_pow_right₀ hx (by decide))) le_rfl
    _ = (n:ℝ)^8*4 := by ring
    _ ≤ (n:ℝ)^9 := by
      rw [pow_succ (n:ℝ) 8]
      exact mul_le_mul_of_nonneg_left h₄ (by positivity)

theorem jumpCost_bound (hn : 64 ≤ n) (hm : m ≤ n^6) (hc : 0 ≤ c)
    (hcost : c ≤ (2:ℝ)^(n^a)) : (1+c^2)^m ≤ (2:ℝ)^(n^(a+7)) := by
  have h₁ : 1 ≤ n^a := one_le_pow₀ (by omega)
  have h₂ : n^a*2 + 1 ≤ n^(a+1) := by
    rw [pow_succ]
    have h := Nat.mul_le_mul_left (n^a) hn
    omega
  have hb : 1+c^2 ≤ (2:ℝ)^(n^(a+1)) := by
    calc
      _ ≤ (2:ℝ)^(n^a*2) + (2:ℝ)^(n^a*2) := by
        rw [pow_mul]
        exact add_le_add (one_le_pow₀ (one_le_pow₀ (by norm_num)))
          (pow_le_pow_left₀ hc hcost _)
      _ = (2:ℝ)^(n^a*2+1) := by rw [pow_succ,mul_two ((2:ℝ)^(n^a*2))]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) h₂
  refine (pow_le_pow_left₀ (by positivity) hb m).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by norm_num) ((Nat.mul_le_mul_left _ hm).trans_eq
    (pow_add n (a+1) 6).symm)

theorem jumpBias_bound (hM : 0 < M) (hn : 64 ≤ n) (h₁ : M ≤ n)
    (hδ : 0 < δ) (h₃ : δ⁻¹ ≤ n) (hm : m ≤ n^6) (hc : 0 ≤ c)
    (hcost : c ≤ (2:ℝ)^(n^a)) : (jumpBias δ M c m)⁻¹ ≤ (2:ℝ)^(n^(a+10)) := by
  rw [jumpBias,inv_inv]
  have he : (n:ℝ)^9 ≤ (2:ℝ)^(n^9) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n^9)).le
  refine (mul_le_mul ((jumpDenom_bound hM hn h₁ hδ h₃ hm).trans he)
    (jumpCost_bound hn hm hc hcost) (by positivity) (by positivity)).trans ?_
  rw [← pow_add]
  have ha : 1 ≤ n := by omega
  have h₂ := pow_le_pow_right₀ ha (show 9 ≤ a+9 by omega)
  have h₄ := pow_le_pow_right₀ ha (show a+7 ≤ a+9 by omega)
  have h₅ : n^(a+9) * 2 ≤ n^(a+9) * n := Nat.mul_le_mul_left _ (by omega)
  apply pow_le_pow_right₀ (by norm_num)
  rw [pow_succ n (a+9)]
  omega

end SarnakK.PrimeTransfer
