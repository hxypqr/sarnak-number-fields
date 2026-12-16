module

public import SarnakK.SeedRate
public import SarnakK.SeedSites

/-!
# The same query probability controls both sample size and variance
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

def rowsCost (K : Type) [Field K] [NumberField K] (m : ℕ) (D A : ℝ) :=
  (normCap K m : ℝ) + D*(normScale K m:ℝ)^2*A

theorem rowsCost_le {m : ℕ} {D A : ℝ} :
    rowsCost K m D A ≤ ((base K:ℝ)^2 + D*A)*(normScale K m:ℝ)^2 := by
  unfold rowsCost
  rw [cap_scale]
  have h := scale_one K m
  nlinarith only [mul_le_mul_of_nonneg_right
    (show (normScale K m:ℝ) ≤ (normScale K m:ℝ)^2 by nlinarith only [h])
      (sq_nonneg (base K:ℝ))]

theorem rowsCost_size {m : ℕ} {D A H : ℝ}
    (hH : (normScale K m:ℝ)^2 ≤ H)
    (h : 4*((base K:ℝ)^2 + D*A) ≤ (m:ℝ)) :
    4 * rowsCost K m D A ≤ H * m := by
  calc
    _ ≤ 4*(((base K:ℝ)^2 + D*A)*(normScale K m:ℝ)^2) :=
      mul_le_mul_of_nonneg_left rowsCost_le (by norm_num)
    _ = (4*((base K:ℝ)^2 + D*A))*(normScale K m:ℝ)^2 := by ring
    _ ≤ (m:ℝ)*H := mul_le_mul h hH (by positivity) (Nat.cast_nonneg _)
    _ = _ := mul_comm _ _

theorem Prepared.small_variance (hg : 0 < γ) (h : Suitable n R ℓ α)
    {H D : ℝ} (hD : 0 < D) {k : ℕ} (hk : 10*k+2 ≤ R)
    (hH : (normScale K P.D.m:ℝ)^2 ≤ H)
    (hb : ((base K:ℝ)^2+D)*(k:ℝ)^2 ≤ (P.D.m:ℝ)) :
    ((normCap K P.D.m:ℝ) + D*(normScale K P.D.m:ℝ)^2)/H *
        ((k:ℝ)^2 / ((P.cut hg h).U * sampleProb P.D.m ℓ ^ k)) ≤
      (P.D.m:ℝ)⁻¹ := by
  have hQ : 0 < (normScale K P.D.m:ℝ) := zero_lt_one.trans_le (scale_one K _)
  have h₀ : 0 < H := (pow_pos hQ 2).trans_le hH
  have hD' : ((normCap K P.D.m:ℝ)+D*(normScale K P.D.m:ℝ)^2)/H ≤ (base K:ℝ)^2+D := by
    rw [div_le_iff₀ h₀]
    have z := rowsCost_le (K:=K) (D:=D) (A:=1) (m:=P.D.m)
    simp only [rowsCost,mul_one] at z
    exact z.trans (mul_le_mul_of_nonneg_left hH (by positivity))
  have hm := P.one
  have hm' := zero_lt_one.trans_le hm
  have hpow := (pow_le_pow_right₀ hm (show 2 ≤ 2*ℓ by have := h.large; omega)).trans
    (P.variance_gain hg h hk)
  have hp := (pow_pos hm' 2).trans_le hpow
  apply le_trans (mul_le_mul_of_nonneg_right hD' (div_nonneg (sq_nonneg _) hp.le))
  rw [← mul_div_assoc,← one_div,div_le_div_iff₀ hp hm',one_mul]
  exact (mul_le_mul_of_nonneg_right hb hm'.le).trans (by rw [sq] at hpow; exact hpow)

end SarnakK.Seed
