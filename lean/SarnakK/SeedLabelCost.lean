module

public import SarnakK.SeedRoom

/-!
# Uniform estimates for the label count and its cost
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem Suitable.size (h : Suitable n R ℓ α) {m : ℕ} (he : m = 2^n) :
    (ℓ:ℝ) + (α*n+1) ≤ m := by
  have hw : ((R:ℝ)+6)*ℓ ≤ m := by
    exact_mod_cast (show (R+6)*ℓ ≤ m by rw [he]; exact h.width)
  linarith only [h.right,hw]

theorem Prepared.labels (η : ProductIndex K → (𝓞 K)ˣ) (hg : 0 < γ) (h : Suitable n R ℓ α)
    (hl : γ+1 ≤ ℓ) :
    ((P.D.family η).card:ℝ) ≤ normCap K P.D.m * allowance P.D.m ∧
    ((P.D.S ∪ P.D.L).card:ℝ) ≤ normCap K P.D.m * allowance P.D.m := by
  have hs := h.size P.order
  have he : (P.D.m:ℝ) ≤ (P.D.m:ℝ)^2 := by nlinarith only [P.one]
  constructor
  · apply le_trans (P.family_count η hg)
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    apply le_trans (mul_le_mul_of_nonneg_right
      (show γ+2 ≤ Real.exp ℓ by linarith only [hl,Real.add_one_le_exp (ℓ:ℝ)])
      (Real.exp_pos _).le)
    rw [← Real.exp_add,allowance,Real.exp_le_exp]
    exact hs.trans he
  · apply le_trans P.pool_count
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold allowance
    linarith only [hs,hl,he,Real.add_one_le_exp ((P.D.m:ℝ)^2)]

def payloadConstant (K : Type) [Field K] [NumberField K] (p : ℕ) : ℝ :=
  p * Real.log 2 + p * (Module.finrank ℚ K : ℝ) * (1+Real.log (p+1:ℝ))

theorem payload_bound {p m : ℕ} {b : ℝ} (hm : 1 ≤ (m:ℝ))
    (hp : payloadConstant K p ≤ m) (hb : b ≤ (m:ℝ)^6) :
    payloadBits K p b ≤ (m:ℝ)^7 := by
  have h6 := one_le_pow₀ hm (n:=6)
  have hl := Real.log_nonneg (show 1 ≤ (p:ℝ)+1 by simp)
  calc
    _ ≤ payloadConstant K p * (m:ℝ)^6 := by
      unfold payloadBits payloadConstant
      rw [add_mul, mul_assoc ((p:ℝ)*(Module.finrank ℚ K:ℝ))]
      apply add_le_add
      · exact le_mul_of_one_le_right
          (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))) h6
      · exact mul_le_mul_of_nonneg_left
          (by nlinarith only [hb,mul_le_mul_of_nonneg_left h6 hl]) (by positivity)
    _ ≤ (m:ℝ)*(m:ℝ)^6 := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

end SarnakK.Seed
