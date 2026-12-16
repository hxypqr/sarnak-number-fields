module

public import SarnakK.SeedCap

/-!
# A uniform exponential majorant for the initial weight cap
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem dyadic_log_bound {m : ℕ} (he : m = 2^n) (hn : 4 ≤ n) :
    4 * Real.log m ≤ (m:ℝ) := by
  have h : 4*n ≤ 2^n := by
    clear he
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ i hi ih => rw [pow_succ]; omega
  have h' : 4*(n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast h
  rw [he,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have hl := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)
  nlinarith only [h',mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) n)]

theorem Suitable.exponents (h : Suitable n R ℓ α) {m : ℕ} (he : m = 2^n) :
    6 + (m+(R+8)*ℓ) ≤ 4*m := by
  have hw : (R+6)*ℓ ≤ m := by rw [he]; exact h.width
  have := h.large
  simp only [add_mul] at hw ⊢
  omega

theorem Prepared.cap_small (hg : 0 < γ) (h : Suitable n R ℓ α)
    (hc : 3*(invNorm a * γ)⁻¹ ≤ (P.D.m:ℝ)) :
    (P.cut hg h).ceiling ≤ Real.exp ((P.D.m:ℝ)^2) := by
  let m := (P.D.m:ℝ)
  have h1 : 1 ≤ m := P.one
  have hm : 0 < m := zero_lt_one.trans_le h1
  have ha := P.den_pos
  have hL : 4 * Real.log m ≤ m :=
    dyadic_log_bound P.order (by have := h.start; omega)
  have hC : (invNorm a * γ)⁻¹ * (2*m^5+1) ≤ m^6 := by
    calc
      _ ≤ (invNorm a * γ)⁻¹ * (3*m^5) := mul_le_mul_of_nonneg_left
        (by linarith only [one_le_pow₀ h1 (n:=5)]) (by positivity)
      _ = 3*(invNorm a * γ)⁻¹*m^5 := by ring
      _ ≤ m*m^5 := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = m^6 := by ring
  apply le_trans (P.cap_bound hg h)
  calc
    _ ≤ m^6 * m^(P.D.m+(R+8)*ℓ) := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ m^(4*P.D.m) := by rw [← pow_add]; exact pow_le_pow_right₀ h1 (h.exponents P.order)
    _ = Real.exp ((4*m) * Real.log m) := by
      rw [show 4*m = ((4*P.D.m:ℕ):ℝ) by simp [m], Real.exp_nat_mul, Real.exp_log hm]
    _ ≤ _ := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hL hm.le])

end SarnakK.Seed
