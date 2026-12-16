module

public import SarnakK.MarkWaveScaledPoly
public import SarnakK.MarkWaveNet
public import SarnakK.MarkWaveMonomial
public import SarnakK.RaisingBridgeRescale

/-!
# Uniform heights of rational polynomial compositions

The common denominator and the count of possible monomials both have
tower bounds, including when the degree and dimension vary together.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open MvPolynomial Hecke MarkWave Horizontal
open scoped Classical BigOperators

namespace MarkWave

def substitutionCost (s b : ℕ) :=
  let D := b.factorial
  let A := D*(b+1)
  let N := (s+1)^b
  b + D^(s+1) + N*((N*A)^s*A)

theorem substitutionCost_tower {s b : ℕ → ℕ} (hs : TowerBound s) (hb : TowerBound b) :
    TowerBound (fun n => substitutionCost (s n) (b n)) := by
  have hD := factorial_bound hb
  have hA := hD.mul (hb.add (TowerBound.const 1))
  have hN := variable_power (hs.add (TowerBound.const 1)) hb
  exact (hb.add (variable_power hD (hs.add (TowerBound.const 1)))).add
    (hN.mul ((variable_power (hN.mul hA) hs).mul hA))

theorem le_substitutionCost (s b : ℕ) : b ≤ substitutionCost s b := by
  exact (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

end MarkWave

namespace PolySize

variable {I J : Type} [Fintype I] [Fintype J] {s b : ℕ} {p : MvPolynomial J ℚ}
  {f : J → MvPolynomial I ℚ}

omit [Fintype J] in
theorem scaled (hp : PolySize s b p) :
    ScaledPoly b.factorial (b.factorial*(b+1)) p := fun a =>
  ScaledCoeff.of_size (hp.num a) (hp.den a)

theorem compose (hp : PolySize s b p) (hf : ∀ i, PolySize s b (f i))
    (hJ : Fintype.card J ≤ b) (hI : Fintype.card I ≤ b) :
    PolySize (s*s) (substitutionCost s b) (bind₁ f p) := by
  let D := b.factorial
  let A := D*(b+1)
  let N := (s+1)^b
  have hN (i) : (f i).support.card ≤ N :=
    (polynomial_card (hf i).degree).trans (Nat.pow_le_pow_right (by positivity) hI)
  have hD : D ≤ N*A := (Nat.le_mul_of_pos_right _ (Nat.succ_pos b)).trans
    (Nat.le_mul_of_pos_left _ (by unfold N; positivity))
  have hb : ScaledPoly (D^(s+1)) (N*((N*A)^s*A)) (bind₁ f p) := by
    intro m
    rw [p.as_sum,map_sum,coeff_sum]
    refine ScaledCoeff.sum ((polynomial_card hp.degree).trans
      (Nat.pow_le_pow_right (by positivity) hJ)) ?_
    intro n hn
    exact ScaledPoly.monomial (fun i => (hf i).scaled) hN hD
      ((le_totalDegree hn).trans hp.degree) (hp.scaled n) m
  have hd : 0 < D^(s+1) := pow_pos (Nat.factorial_pos _) _
  refine ⟨(substitution_degree f (fun i => (hf i).degree) p).trans
    (Nat.mul_le_mul_right _ hp.degree),fun m => ?_,fun m => ?_⟩
  · exact ((hb m).size hd).1.trans (Nat.le_add_left _ _)
  exact ((hb m).size hd).2.trans ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _))

end PolySize
end SarnakK.PrimeTransfer
