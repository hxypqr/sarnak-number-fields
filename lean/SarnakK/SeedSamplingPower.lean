module

public import SarnakK.SeedTailControl

/-!
# Cancellation of the sampling and multiplicity factors
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

def sampleProb (m ℓ : ℕ) : ℝ := ((m:ℝ)^(10*ℓ))⁻¹

theorem Prepared.sample_pos (ℓ : ℕ) : 0 < sampleProb P.D.m ℓ :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans_le P.one) _)

theorem Prepared.sample_le (ℓ : ℕ) : sampleProb P.D.m ℓ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ P.one)

theorem Prepared.variance_gain (hg : 0 < γ) (h : Suitable n R ℓ α)
    {k : ℕ} (hk : 10*k+2 ≤ R) :
    (P.D.m:ℝ)^(2*ℓ) ≤ (P.cut hg h).U * (sampleProb P.D.m ℓ)^k := by
  have hm : 0 < (P.D.m:ℝ) := zero_lt_one.trans_le P.one
  change (P.D.m:ℝ)^(2*ℓ) ≤ (P.D.m:ℝ)^(R*ℓ) * (((P.D.m:ℝ)^(10*ℓ))⁻¹)^k
  rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),← pow_mul,← pow_add]
  apply pow_le_pow_right₀ P.one
  rw [show 2*ℓ+10*ℓ*k = (10*k+2)*ℓ by ring]
  exact Nat.mul_le_mul_right _ hk

theorem Prepared.size_gain (hg : 0 < γ) (h : Suitable n R ℓ α) :
    (P.cut hg h).V / (P.cut hg h).U * sampleProb P.D.m ℓ =
      ((P.D.m:ℝ)^(2*ℓ))⁻¹ := by
  let m := (P.D.m:ℝ)
  have hm : 0 < m := zero_lt_one.trans_le P.one
  change m^((R+8)*ℓ) / m^(R*ℓ) * (m^(10*ℓ))⁻¹ = (m^(2*ℓ))⁻¹
  rw [← div_eq_mul_inv,div_div,← pow_add,← one_div,
    div_eq_div_iff (by positivity) (by positivity),← pow_add,one_mul]
  congr 1
  ring

theorem Prepared.size_charge (hg : 0 < γ) (h : Suitable n R ℓ α) (L : ℝ) :
    (P.D.mass⁻¹ * (P.cut hg h).V) *
      (L * P.D.mass / (P.cut hg h).U * sampleProb P.D.m ℓ) =
        L / (P.D.m:ℝ)^(2*ℓ) := by
  have hp := P.mass_pos hg h.three
  calc
    _ = L * (P.D.mass⁻¹ * P.D.mass) *
        ((P.cut hg h).V / (P.cut hg h).U * sampleProb P.D.m ℓ) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hp.ne',mul_one,P.size_gain hg h,div_eq_mul_inv]

end SarnakK.Seed
