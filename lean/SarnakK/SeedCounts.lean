module

public import SarnakK.SeedCapLimit

/-!
# Bounds for the number of labels in a resolving period
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {a : 𝓞 K}
    {n R ℓ : ℕ} {α γ : ℝ} (P : Prepared a n α γ)

theorem list_card_bound {S : Finset (𝓞 K)} {B : ℕ}
    (hne : ∀ i ∈ S, i ≠ 0) (hB : ∀ i ∈ S, Ideal.absNorm (Ideal.span {i}) ≤ B) :
    (S.card : ℝ) ≤ B * ∑ i ∈ S, invNorm i := by
  rw [mul_sum]
  have hp (i : 𝓞 K) (hi : i ∈ S) : 1 ≤ (B:ℝ) * invNorm i := by
    have hm : 0 < (Ideal.absNorm (Ideal.span {i}):ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero
        (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp (hne i hi))))
    rw [invNorm,← div_eq_mul_inv,one_le_div hm]
    exact Nat.cast_le.mpr (hB i hi)
  simpa using sum_le_sum hp

theorem list_norm_bound {S : Finset (𝓞 K)} {B : ℕ}
    (hB : ∀ i ∈ S, Ideal.absNorm (Ideal.span {i}) ≤ B) :
    Ideal.absNorm (listPeriod S) ≤ B^S.card := by
  rw [listPeriod,map_prod,← prod_const]
  exact Finset.prod_le_prod hB

variable (η : ProductIndex K → (𝓞 K)ˣ)

theorem Prepared.period_upper :
    Ideal.absNorm (P.D.period η) ≤
      normCap K P.D.m ^ ((P.D.family η).card + (P.D.S ∪ P.D.L).card) := by
  rw [ProductData.period,map_mul,pow_add]
  exact Nat.mul_le_mul (list_norm_bound fun i hi => (P.family_range η i hi).2)
    (list_norm_bound P.primes)

theorem Prepared.family_count (hg : 0 < γ) :
    ((P.D.family η).card:ℝ) ≤ normCap K P.D.m * ((γ+2) * Real.exp (α*n+1)) := by
  have h := list_card_bound (P.D.family_ne η) (fun i hi => (P.family_range η i hi).2)
  rw [P.D.mass_eq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (P.mass_exp hg) (Nat.cast_nonneg _))

theorem Prepared.pool_count :
    ((P.D.S ∪ P.D.L).card:ℝ) ≤ normCap K P.D.m * (α*n+1+(γ+2)) := by
  have h := list_card_bound (fun _ hi => P.D.nonzero hi) P.primes
  rw [sum_union P.D.disjoint] at h
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add P.small_hi P.large_hi) (Nat.cast_nonneg _))

end SarnakK.Seed
