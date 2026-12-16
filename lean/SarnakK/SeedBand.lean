module

public import SarnakK.SeedLarge

/-!
# Selecting the last exponent from the norm already accumulated

Write b = 2 to the power of the degree. For the partial norm H the
last exponent is 2M minus the integer logarithm of H to base b.
This puts the product near b^(2M) and requires only bands in [M,2M].
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset Hecke PrimeTransfer
open scoped Classical

def finalIndex (b M H : ℕ) : ℕ := 2*M - Nat.log b H

theorem finalIndex_spec {b M H : ℕ} (hb : 1 < b) (hH : 0 < H) (h : H ≤ b^M) :
    let i := finalIndex b M H
    i ∈ Icc M (2*M) ∧ b^(2*M) ≤ H * b^i ∧ H * b^i ≤ b^(2*M+1) := by
  have hn := Nat.pow_log_le_self b hH.ne'
  have hu := Nat.lt_pow_succ_log_self hb H
  have hl : Nat.log b H ≤ M := by
    by_contra! ht
    exact (Nat.pow_lt_pow_right hb ht).not_ge (hn.trans h)
  dsimp only [finalIndex]
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_,?_⟩
  · refine le_trans ?_ (Nat.mul_le_mul_right _ hn)
    rw [← pow_add,show Nat.log b H + (2*M-Nat.log b H) = 2*M by omega]
  · refine (Nat.mul_le_mul_right _ hu.le).trans ?_
    rw [← pow_add,show (Nat.log b H).succ + (2*M-Nat.log b H) = 2*M+1 by omega]

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)
local notation "dK" => Module.finrank ℚ K

def base (K : Type) [Field K] [NumberField K] : ℕ := 2 ^ Module.finrank ℚ K

theorem base_gt (K : Type) [Field K] [NumberField K] : 1 < base K :=
  one_lt_pow₀ (by decide) (Module.finrank_pos (R := ℚ) (M := K)).ne'

theorem band_norm {i : ℕ} {x : 𝓞 K} (hx : x ∈ A.T (2^i)) :
    (3:ℝ)/4 * ((base K ^ i : ℕ) : ℝ) ≤ Ideal.absNorm (Ideal.span {x}) ∧
    (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ (5:ℝ)/4 * ((base K ^ i : ℕ) : ℝ) := by
  have he : base K ^ i = ((2:ℕ)^i)^dK := by
    rw [base,← pow_mul,← pow_mul,Nat.mul_comm]
  rw [he,Nat.cast_pow]
  exact (A.bounds _ _ hx).2

theorem band_upper {i : ℕ} {x : 𝓞 K} (hx : x ∈ A.T (2^i)) :
    Ideal.absNorm (Ideal.span {x}) ≤ base K ^ (i+1) := by
  have hb : (2:ℝ) ≤ (base K:ℝ) := by exact_mod_cast (show 2 ≤ base K from base_gt K)
  have h : (Ideal.absNorm (Ideal.span {x}) : ℝ) ≤ (base K ^ (i+1) : ℕ) := by
    rw [pow_succ',Nat.cast_mul]
    exact (band_norm A hx).2.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  exact_mod_cast h

def partialNorm (a : 𝓞 K) (F : Finset (𝓞 K)) : ℕ :=
  Ideal.absNorm (Ideal.span {a}) * ∏ i ∈ F, Ideal.absNorm (Ideal.span {i})

theorem partialNorm_bounds {m : ℕ} (hm : 2 ≤ m) {a : 𝓞 K} (ha : a ≠ 0)
    (ha' : Ideal.absNorm (Ideal.span {a}) ≤ base K ^ m)
    {S F : Finset (𝓞 K)} (hs : S ⊆ dyadicSet A (Ico m (m*m)))
    (hf : F ∈ S.powersetCard m) :
    0 < partialNorm a F ∧ partialNorm a F ≤ base K ^ (m^5) := by
  obtain ⟨hF,hcard⟩ := mem_powersetCard.mp hf
  constructor
  · apply Nat.mul_pos (Nat.pos_of_ne_zero
      (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha)))
    refine prod_pos fun x hx => Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp ?_)
    exact (dyadic_prime A.T A.bounds _ x (hs (hF hx))).ne_zero
  · have h (x : 𝓞 K) (hx : x ∈ F) :
        Ideal.absNorm (Ideal.span {x}) ≤ base K ^ (m*m) := by
      obtain ⟨i,hi,hx⟩ := mem_biUnion.mp (hs (hF hx))
      exact (band_upper A hx).trans (Nat.pow_le_pow_right (base_gt K).le (mem_Ico.mp hi).2)
    refine (Nat.mul_le_mul ha' (prod_le_prod h)).trans ?_
    rw [prod_const,hcard,← pow_mul,← pow_add]
    apply Nat.pow_le_pow_right (base_gt K).le
    have h₁ : m ≤ m^3 := by simpa using Nat.pow_le_pow_right (by omega : 0 < m) (by decide : 1 ≤ 3)
    have h₂ := Nat.mul_le_mul_left (m^3) (show 2 ≤ m^2 by nlinarith)
    nlinarith only [h₁,h₂]

end SarnakK.Seed
