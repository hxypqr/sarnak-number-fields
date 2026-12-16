module

public import SarnakK.RaisingBridgeRestore

/-!
# The two different diagonals in the label experiment

For a prime push, the full diagonal is removed exactly. For conditional
means, only the ordinary energy of one mean occurs on the diagonal.
Keeping the actual and auxiliary sums on the same ordered pairs gives
a comparison at a cost proportional to the largest prime weight.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {P : Finset (𝓞 K)}

def distinctCross (P : Finset (𝓞 K)) (X : 𝓞 K → Test) : ℝ :=
  ∑ p ∈ P, primeWeight P p * ∑ q ∈ P.erase p, primeWeight P q * testCross (X p) (X q)

theorem weighted_diagonal (X : 𝓞 K → Test)
    (hf : ∀ p ∈ P, (Function.support (X p)).Finite) :
    testEnergy (∑ p ∈ P, primeWeight P p • X p) = distinctCross P X +
      ∑ p ∈ P, primeWeight P p ^ 2 * testEnergy (X p) := by
  rw [energy_weighted P (primeWeight P) X hf, distinctCross, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_erase_add P (fun q => primeWeight P q * testCross (X p) (X q)) hp,
    testCross_self]
  ring

theorem offDiagonal_eq_distinct (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    {D : Test} (hd : (Function.support D).Finite) :
    offDiagonalEnergy P D = distinctCross P (fun p => primePush p D) := by
  have hf (p : 𝓞 K) (h : p ∈ P) := finite_primePush (prime_sign (hp p h)).1 hd
  rw [offDiagonalEnergy, averagePush, weighted_diagonal (P := P) (fun p => primePush p D) hf,
    add_sub_assoc]
  refine add_eq_left.mpr (sub_eq_zero.mpr (Finset.sum_congr rfl fun p h => ?_))
  rw [primePush_diagonal (prime_sign (hp p h)).1]

theorem conditional_diagonal (hne : P.Nonempty)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    {X : 𝓞 K → Test} (hf : ∀ p ∈ P, (Function.support (X p)).Finite)
    {G : ℝ} (hg : ∀ p ∈ P, testEnergy (X p) ≤ G) :
    |testEnergy (∑ p ∈ P, primeWeight P p • X p) - distinctCross P X| ≤
      2 / (P.card : ℝ) * G := by
  rw [weighted_diagonal X hf, add_sub_cancel_left,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (sq_nonneg _) (testEnergy_nonneg _))]
  calc
    _ ≤ ∑ p ∈ P, primeWeight P p * (2 / (P.card : ℝ) * G) := by
      refine Finset.sum_le_sum fun p h => ?_
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (primeWeight_card hne hp hsize p h)
        (hg p h) (testEnergy_nonneg _) (by positivity)) (primeWeight_nonneg _ _)
    _ = _ := by rw [← Finset.sum_mul, primeWeight_sum hne hp, one_mul]

variable {ι κ ν : Type} [Fintype ι] [Fintype κ] [Fintype ν]

theorem pairSample_of_distinct {E : LiftExperiment ι κ ν}
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    {D : Test} (hd : (Function.support D).Finite)
    {X : 𝓞 K → Test} (hf : ∀ p ∈ P, (Function.support (X p)).Finite)
    {G g z : ℝ} (hg : ∀ p ∈ P, testEnergy (X p) ≤ G)
    {f : ι → ℝ} (hbound : ∀ i, |f i| ≤ g * E.overlap i)
    (hfit : |distinctCross P (fun p => primePush p D) - ∑ i, E.pairs i * f i| +
      |distinctCross P X - ∑ i, E.auxPairs i * f i| + 2 / (P.card : ℝ) * G ≤ z) :
    PairSample E g z (offDiagonalEnergy P D)
      (testEnergy (∑ p ∈ P, primeWeight P p • X p)) := by
  refine ⟨f,hbound,?_⟩
  rw [offDiagonal_eq_distinct hp hd]
  have h := conditional_diagonal hne hp hsize hf hg
  have h' := abs_sub_le (testEnergy (∑ p ∈ P, primeWeight P p • X p))
    (distinctCross P X) (∑ i, E.auxPairs i * f i)
  linarith only [h,h',hfit]

end SarnakK.PrimeTransfer
