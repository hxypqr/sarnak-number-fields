module

public import SarnakK.SeedThresholds

/-!
# Power savings for the lower multiplicity cut
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem ProductData.sym_eq (D : ProductData K) :
    symMass D.S (fun i => (Ideal.absNorm (D.primeIdeal i) : ℝ)⁻¹) D.m =
      symMass D.S invNorm D.m := by
  refine sum_congr rfl fun F hf => prod_congr rfl fun i hi => ?_
  exact D.prime_weight (mem_union_left _ ((mem_powersetCard.mp hf).1 hi))

theorem Prepared.one : (1:ℝ) ≤ P.D.m :=
  by exact_mod_cast (show 1 ≤ P.D.m from le_trans (by decide) P.valid)

include P in
theorem Prepared.den_pos : 0 < invNorm a := by
  have ha := P.D.nz
  rw [P.denom] at ha
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha))))

theorem Prepared.power_save (h : Suitable n R ℓ α) :
    (P.D.m:ℝ)^(R*ℓ) *
      (((∑ i ∈ P.D.S, invNorm i) / ((P.D.m:ℝ)+1))^((R+2)*ℓ)) ≤
      ((P.D.m:ℝ)^ℓ)⁻¹ := by
  let m := (P.D.m:ℝ)
  let A := ∑ i ∈ P.D.S, invNorm i
  have hm : 0 < m := zero_lt_one.trans_le P.one
  have ha : 0 ≤ A := sum_nonneg fun i _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  have hp : A^(R+2) ≤ m := by
    have z := (pow_le_pow_left₀ ha P.small_hi (R+2)).trans h.small
    simpa only [m,P.order,Nat.cast_pow,Nat.cast_ofNat] using z
  change m^(R*ℓ) * (A/(m+1))^((R+2)*ℓ) ≤ (m^ℓ)⁻¹
  rw [div_pow,← mul_div_assoc,div_le_iff₀ (by positivity),← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ m^(R*ℓ) * m^ℓ * m^ℓ := by
      rw [pow_mul A]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hp ℓ) (by positivity))
        (by positivity)
    _ = m^((R+2)*ℓ) := by rw [← pow_add,← pow_add]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ hm.le (by linarith) _

theorem Prepared.polynomial_save (h : Suitable n R ℓ α) :
    (2*(P.D.m:ℝ)^5+1) / (P.D.m:ℝ)^ℓ ≤ 3/(P.D.m:ℝ) := by
  have hm := P.one
  have hpos : 0 < (P.D.m:ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) hpos]
  calc
    _ ≤ (3*(P.D.m:ℝ)^5)*P.D.m :=
      mul_le_mul_of_nonneg_right (by linarith only [one_le_pow₀ hm (n:=5)]) hpos.le
    _ = 3*(P.D.m:ℝ)^6 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm
      (show 6 ≤ ℓ from le_trans (by decide) h.large)) (by norm_num)

end SarnakK.Seed
