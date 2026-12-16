module

public import SarnakK.SeedTailControl

/-!
# Two-sided estimates for the normalizing mass
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem invNorm_nonneg (i : 𝓞 K) : 0 ≤ invNorm i :=
  inv_nonneg.mpr (Nat.cast_nonneg _)

theorem symMass_exp (S : Finset (𝓞 K)) (k : ℕ) :
    symMass S invNorm k ≤ Real.exp (∑ i ∈ S, invNorm i) := by
  calc
    _ ≤ ∑ F ∈ S.powerset, ∏ i ∈ F, invNorm i := by
      exact sum_le_sum_of_subset_of_nonneg
        (fun _ hf => mem_powerset.mpr (mem_powersetCard.mp hf).1)
        (fun _ _ _ => prod_nonneg fun i _ => invNorm_nonneg i)
    _ = ∏ i ∈ S, (invNorm i + 1) := (prod_add_one S).symm
    _ ≤ _ := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i _ => add_nonneg (invNorm_nonneg i) zero_le_one)
        (fun i _ => Real.add_one_le_exp _)

theorem Prepared.lower_full (hg : 0 < γ) (h : Suitable n R ℓ α) :
    invNorm a * (γ/(2*(P.D.m:ℝ)^5+1)) * ((P.D.m:ℝ)⁻¹)^P.D.m ≤ P.D.mass := by
  have hm : 0 < (P.D.m:ℝ) := zero_lt_one.trans_le P.one
  have ha := P.den_pos
  apply le_trans _ P.mass_lower
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply symMass_lower _ _ (fun i _ => invNorm_nonneg i) _ P.atom (by positivity) (by positivity)
  rw [mul_add,mul_inv_cancel₀ hm.ne']
  linarith only [P.atom_cost,h.three,P.small_lo]

theorem Prepared.mass_exp (hg : 0 < γ) :
    P.D.mass ≤ (γ+2) * Real.exp (α*n+1) := by
  have hd : invNorm P.D.a ≤ 1 :=
    inv_le_one_of_one_le₀ (by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr
        (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp P.D.nz)))
  have hl (F : Finset (𝓞 K)) (hf : F ∈ P.D.S.powersetCard P.D.m) :
      (∑ i ∈ P.D.R F, invNorm i) ≤ γ+2 :=
    (sum_le_sum_of_subset_of_nonneg (P.D.cover F hf)
      (fun i _ _ => invNorm_nonneg i)).trans P.large_hi
  unfold ProductData.mass
  apply le_trans (mul_le_of_le_one_left
    (sum_nonneg (fun _ _ => mul_nonneg (prod_nonneg fun i _ => invNorm_nonneg i)
      (sum_nonneg fun i _ => invNorm_nonneg i))) hd)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    ((symMass_exp P.D.S P.D.m).trans (Real.exp_le_exp.mpr P.small_hi)) (by positivity))
  rw [symMass,mul_sum]
  refine sum_le_sum fun F hf => ?_
  rw [mul_comm (γ+2)]
  exact mul_le_mul_of_nonneg_left (hl F hf) (prod_nonneg fun i _ => invNorm_nonneg i)

end SarnakK.Seed
