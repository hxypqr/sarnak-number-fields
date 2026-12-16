module

public import SarnakK.RowSignWeights
public import SarnakK.RowSignNormalized

/-!
# Weighted Gowers comparison for a small prime product
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open NumberField PrimeTransfer Hecke

variable {K : Type} [Field K] [NumberField K] {P N J n : ℕ} {δ : ℝ}
local notation "dK" => Module.finrank ℚ K

/-- Uniformity on a residue slice, averaged with any weights of small
maximum. The condition on N ensures that each selected batch admits
a common modulus of comparable size. -/
theorem sliceAverage_weighted (hj : 0 < J) (e : Coordinates K) (A : BallSupply K)
    [∀ p : ↥(A.T P), Fintype (LatticeClass p.val)]
    (hN : 2 * (2 * P^dK)^(J^(n+1)) ≤ N)
    (w : ↥(A.T P) → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (ha : ∀ i, w i ≤ δ) (f : 𝓞 K → ℂ) (hf : ∀ x ∈ cube e N, ‖f x‖ ≤ 1) :
    (∑ i, w i * sliceAverage (cube e N) i.val (n+1) f) ≤
      ((6:ℝ)^dK)^(2^(n+1) : ℕ) * (complexBoxUniformity (cube e N) (n+1) f ^ (2^(n+1) : ℕ) +
        ((n:ℝ)+1) / (J:ℝ)) + δ * (↑(J^(n+1) : ℕ) : ℝ) := by
  have hp (i : ↥(A.T P)) : i.val ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (A.bounds P _ i.property).1.ne_zero
  refine weighted_of_batches w _ (by positivity) hw hs ha
    (fun i => sliceAverage_le_one _ _ _ f (hp i) hf) ?_ ?_
  · rw [pow_succ (2 : ℕ),pow_mul,pow_mul]
    positivity
  intro s hs'
  let a (i : ↥s) := i.val.val
  have hcard : Fintype.card ↥s = J^(n+1) := by rw [Fintype.card_coe,hs']
  have hcop : Pairwise fun i j => IsCoprime (Ideal.span {a i}) (Ideal.span {a j}) := by
    intro i j hij
    have h₁ := (A.bounds P (a i) i.val.property).1
    have h₂ := (A.bounds P (a j) j.val.property).1
    exact prime_ideal_coprime (Ideal.isPrime_of_prime h₁) h₁.ne_zero
      (Ideal.isPrime_of_prime h₂) h₂.ne_zero
      (fun he => hij (Subtype.ext (Subtype.ext (A.inj P i.val.property j.val.property he))))
  have hc (i : ↥s) : Ideal.absNorm (Ideal.span {a i}) ≤ 2 * P^dK := by
    have h : (Ideal.absNorm (Ideal.span {a i}) : ℝ) ≤ 2 * (P:ℝ)^dK :=
      (A.bounds P (a i) i.val.property).2.2.trans
        (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
    exact_mod_cast h
  have ht : 2 * (∏ i, Ideal.absNorm (Ideal.span {a i})) ≤ N := by
    have hh := Finset.prod_le_prod (s := Finset.univ) (fun i _ => hc i)
    rw [Finset.prod_const,Finset.card_univ,hcard] at hh
    exact (Nat.mul_le_mul_left _ hh).trans hN
  exact sliceAverage_batch hj e a hcard (fun i => hp i.val) hcop ht f hf

end SarnakK
