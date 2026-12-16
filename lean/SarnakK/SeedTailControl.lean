module

public import SarnakK.SeedDecay

/-!
# Explicit vanishing bounds for both tails of the seed
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem Prepared.deviation_cost (h : Suitable n R ℓ α) :
    (∑ i ∈ P.D.S, invNorm i) / (ℓ:ℝ)^2 ≤ ((R:ℝ)+5)/ℓ := by
  have hl : 0 < (ℓ:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) h.large)
  rw [sq,← div_div]
  exact div_le_div_of_nonneg_right
    ((div_le_iff₀ hl).mpr (P.small_hi.trans h.right)) hl.le

theorem Prepared.upper_cost (hg : 0 < γ) (h : Suitable n R ℓ α) :
    (P.cut hg h).upperError ≤ ((R:ℝ)+5)/ℓ + (γ+2)/n :=
  add_le_add (P.deviation_cost h) (div_le_div_of_nonneg_right P.large_hi (Nat.cast_nonneg _))

theorem Prepared.sym_nonneg : 0 ≤ symMass P.D.S invNorm P.D.m :=
  symMass_nonneg _ _ (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)) _

set_option maxHeartbeats 1200000 in
theorem Prepared.lower_cost (hg : 0 < γ) (h : Suitable n R ℓ α) :
    (P.cut hg h).lowerError ≤ ((R:ℝ)+5)/ℓ + (invNorm a * γ)⁻¹ * (3/(P.D.m:ℝ)) := by
  unfold CutData.lowerError lowerLoss
  rw [P.D.mass_small,P.D.sym_eq]
  apply add_le_add (P.deviation_cost h)
  have hp := P.mass_pos hg h.three
  have ha := P.den_pos
  have hm : 0 < (P.D.m:ℝ) := zero_lt_one.trans_le P.one
  have hf : 0 < invNorm a * γ := by positivity
  let Z := symMass P.D.S invNorm P.D.m
  let m := (P.D.m:ℝ)
  let F := invNorm a * γ
  have hZ : Z ≤ (F⁻¹ * (2*m^5+1)) * P.D.mass := by
    calc
      Z = (F⁻¹ * (2*m^5+1)) * (invNorm a * (γ/(2*m^5+1)) * Z) := by
        dsimp only [F]
        have hm' : 0 < 2*m^5+1 := by positivity
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left P.mass_lower
        (mul_nonneg (inv_nonneg.mpr hf.le) (by positivity))
  rw [← mul_assoc (P.cut hg h).U]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (P.power_save h) P.sym_nonneg) (inv_nonneg.mpr hp.le))
  calc
    _ ≤ P.D.mass⁻¹ * ((m^ℓ)⁻¹ * (F⁻¹ * (2*m^5+1) * P.D.mass)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ (by positivity)) (by positivity)
    _ = F⁻¹ * ((2*m^5+1)/m^ℓ) := by
      rw [div_eq_mul_inv]
      calc
        _ = (P.D.mass⁻¹ * P.D.mass) * (F⁻¹ * ((2*m^5+1)*(m^ℓ)⁻¹)) := by ring
        _ = _ := by rw [inv_mul_cancel₀ hp.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (P.polynomial_save h) (inv_nonneg.mpr hf.le)

end SarnakK.Seed
