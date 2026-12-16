module

public import SarnakK.SeedAtRate
public import SarnakK.SeedTailLimit

/-!
# An initial dictionary with the data needed by both downstream arguments
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw

structure Start {K : Type} [Field K] [NumberField K]
    (e : Coordinates K) (T : ℕ → ℝ) (U : Ultrafilter ℕ) (n : ℕ) (Z ε : ℝ) where
  a : 𝓞 K
  α : ℝ
  γ : ℝ
  P : Prepared a n α γ
  cut : CutData P.D
  η : ProductIndex K → (𝓞 K)ˣ
  W : EntropyWindow e T U
  b : ℝ
  g : ℝ
  shape : InitialShape W P.D.m Z
  rate : ((cut.seed η).state W b).Rate cut.ceiling g
  cap : cut.ceiling ≤ allowance P.D.m
  upper : g ≤ (P.D.m:ℝ)^2
  loss : cut.lowerError + cut.upperError ≤ ε
  word : EntropyWord ((cut.seed η).state W b)
  err : word.error ≤ ε

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

def slope (α : ℝ) (R : ℕ) := α / ((R:ℝ)+5) * Real.log 2

theorem slope_pos (hα : 0 < α) (R : ℕ) : 0 < slope α R :=
  mul_pos (div_pos hα (by positivity)) (Real.log_pos (by norm_num))

theorem Prepared.rate_bounds (h : Suitable n R ℓ α) :
    slope α R * (n:ℝ)^2 ≤ seedRate P.D.m ℓ ∧ seedRate P.D.m ℓ ≤ (P.D.m:ℝ)^2 := by
  constructor
  · have hl : α / ((R:ℝ)+5) * n ≤ ℓ := by
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      linarith only [h.right]
    rw [seedRate,saving,P.order,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Real.log_pow,slope]
    nlinarith only [mul_le_mul_of_nonneg_right hl (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
      (Real.log_pos (by norm_num : (1:ℝ)<2)).le)]
  · have hp : 0 < saving P.D.m ℓ := pow_pos (zero_lt_one.trans_le P.one) _
    have hu := Real.log_le_log hp (P.saving_le h)
    rw [allowance,Real.log_exp] at hu
    exact hu

end SarnakK.Seed
