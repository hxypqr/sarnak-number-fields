module

public import SarnakK.SeedMassControl
public import SarnakK.SeedSamplingPower

/-!
# The cap of the initial entropy state
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

def CutData.ceiling {D : ProductData K} (C : CutData D) : ℝ := D.mass⁻¹ * C.V

variable (hg : 0 < γ) (h : Suitable n R ℓ α)

theorem Prepared.cap_one (hl : γ+1 ≤ ℓ) : 1 ≤ (P.cut hg h).ceiling := by
  rw [CutData.ceiling,← div_eq_inv_mul,one_le_div (P.mass_pos hg h.three)]
  have hm : Real.exp 1 ≤ (P.D.m:ℝ) := by
    have h4 : 4 ≤ P.D.m := by
      rw [P.order]
      change 2^2 ≤ (2:ℕ)^n
      exact Nat.pow_le_pow_right (by decide) (by have := h.start; omega)
    have hm' : (4:ℝ) ≤ P.D.m := by exact_mod_cast h4
    linarith only [hm',Real.exp_one_lt_d9]
  change P.D.mass ≤ (P.D.m:ℝ)^((R+8)*ℓ)
  calc
    _ ≤ (γ+2) * Real.exp (α*n+1) := P.mass_exp hg
    _ ≤ Real.exp (ℓ:ℝ) * Real.exp (α*n+1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hl,Real.add_one_le_exp (ℓ:ℝ)])
        (Real.exp_pos _).le
    _ ≤ (Real.exp 1)^((R+8)*ℓ) := by
      rw [← Real.exp_add,← Real.exp_nat_mul,Real.exp_le_exp]
      push_cast
      linarith only [h.right,Nat.cast_nonneg (α := ℝ) ℓ]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le hm _

theorem Prepared.cap_bound :
    (P.cut hg h).ceiling ≤ (invNorm a * γ)⁻¹ * (2*(P.D.m:ℝ)^5+1) *
      (P.D.m:ℝ)^(P.D.m+(R+8)*ℓ) := by
  let m := (P.D.m:ℝ)
  have hm : 0 < m := zero_lt_one.trans_le P.one
  have ha := P.den_pos
  have hp : 0 < invNorm a * (γ/(2*m^5+1)) * (m⁻¹)^P.D.m := by positivity
  have hle := one_div_le_one_div_of_le hp (P.lower_full hg h)
  simp only [one_div] at hle
  change P.D.mass⁻¹ * m^((R+8)*ℓ) ≤ _
  apply le_trans (mul_le_mul_of_nonneg_right hle
    (show 0 ≤ m^((R+8)*ℓ) by positivity))
  simp only [mul_inv_rev,inv_div,inv_pow,inv_inv,pow_add,m]
  exact le_of_eq (by ring)

end SarnakK.Seed
