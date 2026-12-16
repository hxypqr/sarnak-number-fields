module

public import SarnakK.MarkWaveCommonCoeff

/-!
# Common-denominator bounds for substitution of a monomial
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open MvPolynomial
open scoped Classical BigOperators

def ScaledPoly {I : Type} (D A : ℕ) (p : MvPolynomial I ℚ) : Prop :=
  ∀ m, ScaledCoeff D A (p.coeff m)

namespace ScaledPoly

variable {I J : Type} {D E A B N : ℕ} {p q : MvPolynomial I ℚ}

theorem constant {x : ℚ} (h : ScaledCoeff D A x) :
    ScaledPoly D A (C x : MvPolynomial I ℚ) := by
  intro m
  rw [coeff_C]
  split
  · exact h
  exact ScaledCoeff.zero

theorem mul (hp : ScaledPoly D A p) (hq : ScaledPoly E B q) (hN : p.support.card ≤ N) :
    ScaledPoly (D*E) (N*A*B) (p*q) := by
  intro m
  rw [p.as_sum,Finset.sum_mul,coeff_sum,mul_assoc N]
  apply ScaledCoeff.sum hN
  intro n _
  rw [coeff_monomial_mul']
  split
  · exact (hp n).mul (hq _)
  exact ScaledCoeff.zero

theorem pow_mul (hp : ScaledPoly D A p) (hq : ScaledPoly E B q) (hN : p.support.card ≤ N)
    (n : ℕ) : ScaledPoly (D^n*E) ((N*A)^n*B) (p^n*q) := by
  induction n with
  | zero => simpa using hq
  | succ n ih =>
    rw [pow_succ',pow_succ',pow_succ',mul_assoc D,mul_assoc (N*A),mul_assoc p]
    exact hp.mul ih hN

theorem prod_mul {f : J → MvPolynomial I ℚ} (hf : ∀ i, ScaledPoly D A (f i))
    (hq : ScaledPoly E B q) (hN : ∀ i, (f i).support.card ≤ N) (S : Finset J) (n : J → ℕ) :
    ScaledPoly (D^(∑ i ∈ S, n i)*E) ((N*A)^(∑ i ∈ S, n i)*B) ((∏ i ∈ S, f i ^ n i)*q) := by
  induction S using Finset.induction_on with
  | empty => simpa using hq
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi,pow_add,pow_add,mul_assoc,mul_assoc,mul_assoc]
    exact (hf i).pow_mul ih (hN i) _

theorem monomial {f : J → MvPolynomial I ℚ} (hf : ∀ i, ScaledPoly D A (f i))
    (hN : ∀ i, (f i).support.card ≤ N) (hD : D ≤ N*A) {s : ℕ} {n : J →₀ ℕ}
    (hn : ∑ i ∈ n.support, n i ≤ s) {x : ℚ} (hx : ScaledCoeff D A x) :
    ScaledPoly (D^(s+1)) ((N*A)^s*A) (bind₁ f (MvPolynomial.monomial n x)) := by
  rw [bind₁_monomial,mul_comm (C x)]
  intro m
  have hh := prod_mul hf (constant hx) hN n.support n m
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hn
  rw [hc,pow_succ,pow_add,pow_add,mul_right_comm _ (D^c) D]
  apply hh.widen
  rw [mul_right_comm _ A]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hD c))

end ScaledPoly
end SarnakK.PrimeTransfer.MarkWave
