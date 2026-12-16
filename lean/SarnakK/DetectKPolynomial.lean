module

public import SarnakK.DetectKDifference

/-!
# Preserving a degree loss through a weighted coordinate formula

Only one changed factor is needed in each product. The expansion
therefore keeps the same loss k, including all terms of degree < k.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.DegreeDrop
open NumberField Malcev Malcev.Terms MvPolynomial
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {d k n : ℕ} {f g : 𝓞 K → ℝ} {I : Type} {w : I → ℕ}
    {x y : 𝓞 K → I → ℝ}

theorem power_delta (hf : (monomials e d).Spans f) (hg : (monomials e d).Spans g)
    (hd : DegreeDrop e d k (fun x => f x - g x)) (n : ℕ) :
    DegreeDrop e (n*d) k (fun x => f x ^ n - g x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero,sub_self]
    exact zero _ _ _
  | succ n ih =>
    simp only [pow_succ,Nat.succ_mul]
    exact product_delta (hf.nat_power _) hg ih hd

theorem prod_delta (hx : ∀ i, (monomials e (w i)).Spans (fun t => x t i))
    (hy : ∀ i, (monomials e (w i)).Spans (fun t => y t i))
    (hd : ∀ i, DegreeDrop e (w i) k (fun t => x t i - y t i)) (S : Finset I) (a : I → ℕ) :
    DegreeDrop e (∑ i ∈ S, a i*w i) k
      (fun t => (∏ i ∈ S, x t i ^ a i) - (∏ i ∈ S, y t i ^ a i)) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,sub_self]
    exact zero _ _ _
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi,Finset.prod_insert hi]
    exact product_delta ((hx i).nat_power _) (Spans.products S fun j => (hy j).nat_power (a j))
      (power_delta (hx i) (hy i) (hd i) _) ih

theorem eval_delta (hx : ∀ i, (monomials e (w i)).Spans (fun t => x t i))
    (hy : ∀ i, (monomials e (w i)).Spans (fun t => y t i))
    (hd : ∀ i, DegreeDrop e (w i) k (fun t => x t i - y t i))
    {p : MvPolynomial I ℚ} (hp : weightedTotalDegree w p ≤ d) :
    DegreeDrop e d k (fun t => p.eval₂ (algebraMap ℚ ℝ) (x t) -
      p.eval₂ (algebraMap ℚ ℝ) (y t)) := by
  simp only [eval₂_eq,← Finset.sum_sub_distrib,← mul_sub]
  apply sums
  intro a ha
  have hw := (le_weightedTotalDegree w ha).trans hp
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul] at hw
  exact ((prod_delta hx hy hd a.support a).raise hw).scalar _

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.DegreeDrop
