module

public import SarnakK.OrderedLevels
public import SarnakK.Amplification

/-!
# Exact score identities for finite-level amplification

Sum the pairing on an arbitrary finite support. This avoids prescribing
a particular containing annulus for each intermediate test.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

def totalPair (P Q : Finset (𝓞 K)) (j : ℕ) (A : 𝓞 K → ℂ) : ℝ :=
  (∑' n, level P (orderedMass Q 1) j n * A n / normN n).re

theorem totalPair_eq (P Q : Finset (𝓞 K)) (j : ℕ) (A : 𝓞 K → ℂ)
    (S : Finset (𝓞 K)) (ha : ∀ n ∉ S, A n = 0) :
    totalPair P Q j A = (harmonic S (level P (orderedMass Q 1) j) A).re := by
  unfold totalPair
  apply congrArg Complex.re
  unfold harmonic
  refine tsum_eq_sum fun n hn => ?_
  rw [ha n hn,mul_zero,zero_div]

theorem totalPair_lower (P Q : Finset (𝓞 K))
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) (j : ℕ)
    (A : 𝓞 K → ℂ) (ha : (Function.support A).Finite) :
    totalPair P Q (j+1) A = totalPair P Q j (lower P A) := by
  let S := ha.toFinset
  have hout : ∀ n ∉ S, A n = 0 := by
    intro n hn
    by_contra h
    exact hn (ha.mem_toFinset.mpr h)
  rw [totalPair_eq P Q _ A S hout,
    totalPair_eq P Q _ (lower P A) _ (lower_support P hp _ A hout),
    trlevels P hp _ (orderedMass_one_mul P Q hp hq hd) S A hout j]

theorem finite_lower (P : Finset (𝓞 K)) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (A : 𝓞 K → ℂ) (ha : (Function.support A).Finite) :
    (Function.support (lower P A)).Finite := by
  have hout : ∀ n ∉ ha.toFinset, A n = 0 := by
    intro n hn
    by_contra h
    exact hn (ha.mem_toFinset.mpr h)
  apply (preimages P ha.toFinset).finite_toSet.subset
  intro n hn
  by_contra h
  exact hn (lower_support P hp _ A hout n h)

theorem totalPair_scale (P Q : Finset (𝓞 K)) (j : ℕ) (A : 𝓞 K → ℂ) (r : ℝ) :
    totalPair P Q j (r • A) = r * totalPair P Q j A := by
  let f n := level P (orderedMass Q 1) j n * A n / normN n
  have he : (fun n => level P (orderedMass Q 1) j n * (r • A) n / normN n) =
      fun n => (r : ℂ) * f n := by
    funext n
    rw [Pi.smul_apply,Complex.real_smul]
    unfold f
    ring
  unfold totalPair
  rw [he,tsum_mul_left,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem totalPair_sub (P Q : Finset (𝓞 K)) (j : ℕ) (A B : 𝓞 K → ℂ)
    (ha : (Function.support A).Finite) (hb : (Function.support B).Finite) :
    totalPair P Q j (A-B) = totalPair P Q j A - totalPair P Q j B := by
  let S := (ha.union hb).toFinset
  have hout (n : 𝓞 K) (hn : n ∉ S) : A n = 0 ∧ B n = 0 := by
    constructor
    · by_contra h
      exact hn ((ha.union hb).mem_toFinset.mpr (Or.inl h))
    · by_contra h
      exact hn ((ha.union hb).mem_toFinset.mpr (Or.inr h))
  rw [totalPair_eq P Q _ (A-B) S (fun n h => by
      rw [Pi.sub_apply,(hout n h).1,(hout n h).2,sub_zero]),
    totalPair_eq P Q _ A S (fun n h => (hout n h).1),
    totalPair_eq P Q _ B S (fun n h => (hout n h).2)]
  simp only [harmonic,Pi.sub_apply,mul_sub,sub_div,Finset.sum_sub_distrib,Complex.sub_re]

end SarnakK.PrimeTransfer
