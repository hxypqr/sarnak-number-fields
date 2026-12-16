module

public import SarnakK.MarkedEndpoints

/-!
# Commuting the two lowerings

The two later marks P and Q stay fixed during a change of length.
The signed pulling operators of the two earlier bands commute
exactly. Thus removal of a single earlier mark at each of the two
lower lengths controls the change of pairing.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable (P Q U V : Finset (𝓞 K))

def bandLoss (A : Test) : ℝ :=
  totalPair P Q 1 (lower U A) - totalPair P Q 1 A

theorem bandLoss_eq (S : Finset (𝓞 K)) (A : Test) (ha : ∀ n ∉ S, A n = 0)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hu : ∀ p ∈ U, Prime (Ideal.span {p}))
    (hup : ∀ p ∈ U, ∀ q ∈ P, Ideal.span {q} ≠ Ideal.span {p})
    (huq : ∀ p ∈ U, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) :
    bandLoss P Q U A = (harmonic S (level P (orderedMass Q 1) 1)
      (fun n => (orderedMass U 1 n - 1) * A n)).re := by
  let W := orderedMass Q 1 * orderedMass P 1
  have hW (p : 𝓞 K) (h : p ∈ U) (m : 𝓞 K) : W (p*m) = W m := by
    unfold W
    rw [Pi.mul_apply,Pi.mul_apply,
      orderedMass_one_mul U Q hu hq huq p h, orderedMass_one_mul U P hu hp hup p h]
  have hz (n : 𝓞 K) : orderedMass U 0 n = 1 := by rw [orderedMass]
  have h0 : level P (orderedMass Q 1) 1 = level U W 0 := by
    funext n
    simp only [W,level,Pi.mul_apply,hz,mul_one,mul_assoc]
  rw [bandLoss,totalPair_eq P Q _ _ _ (lower_support U hu S A ha),
    totalPair_eq P Q _ A S ha,h0,← trlevels U hu W hW S A ha 0,← Complex.sub_re]
  have h1 (n : 𝓞 K) : level U W 1 n = level U W 0 n * orderedMass U 1 n := by
    simp only [level,hz,mul_one]
  unfold harmonic
  rw [← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [h1]
  ring

theorem lower_commute (A : Test) : lower U (lower V A) = lower V (lower U A) := by
  funext m
  simp only [lower,← Finset.sum_neg_distrib,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rw [mul_left_comm q p m]
  ring

theorem same_destination (C : Test) {ε δ : ℝ}
    (hV : |bandLoss P Q V (lower U C)| ≤ ε)
    (hU : |bandLoss P Q U (lower V C)| ≤ δ) :
    |totalPair P Q 1 (lower U C) - totalPair P Q 1 (lower V C)| ≤ ε + δ := by
  unfold bandLoss at hV hU
  rw [lower_commute V U] at hV
  rw [abs_sub_comm] at hV
  exact (abs_sub_le _ (totalPair P Q 1 (lower U (lower V C))) _).trans (add_le_add hV hU)

end SarnakK.PrimeTransfer
