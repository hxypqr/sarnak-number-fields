module

public import SarnakK.AveragedAdjoint
public import SarnakK.ScoreStep

/-!
# A marked Jensen bound for the lowering operator

Averaging squared pullbacks is exactly pairing with the first divisor
mark. This leaves two scalar first moment estimates and one squared
norm estimate for an admissible approximant.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)
variable {P : Finset (𝓞 K)}

theorem primeWeight_nonneg (P : Finset (𝓞 K)) (p : 𝓞 K) : 0 ≤ primeWeight P p := by
  have h : 0 ≤ realMass P :=
    Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (norm_nonneg _)
  unfold primeWeight OrdinaryLaw.mass
  exact inv_nonneg.mpr (mul_nonneg h (Nat.cast_nonneg _))

theorem primeWeight_sum (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p})) :
    ∑ p ∈ P, primeWeight P p = 1 := by
  have hm := realMass_pos hne hp
  calc
    _ = (realMass P)⁻¹ * realMass P := by
      change _ = (realMass P)⁻¹ * (∑ p ∈ P, 1 / ‖normN p‖)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [primeWeight, OrdinaryLaw.mass, normN, Complex.norm_natCast, one_div, mul_inv_rev,
        mul_comm]
    _ = _ := inv_mul_cancel₀ hm.ne'

theorem pull_energy_average (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (C : Test) (hc : (Function.support C).Finite) :
    testEnergy (lower P C) ≤ ∑ p ∈ P, primeWeight P p * testEnergy (primePull p C) := by
  let A := lower P C
  have ha : (Function.support A).Finite := finite_lower P hp C hc
  have h : 2 * testEnergy A ≤ testEnergy A +
      ∑ p ∈ P, primeWeight P p * testEnergy (primePull p C) := by
    have he : testEnergy A =
        ∑ p ∈ P, primeWeight P p * testCross A (primePull p C) := by
      rw [← testCross_self, ← cross_weighted P A ha (primeWeight P) (fun p => primePull p C),
        ← lower_eq_weighted]
    calc
      _ = ∑ p ∈ P, primeWeight P p * (2 * testCross A (primePull p C)) := by
        rw [he, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => mul_left_comm _ _ _
      _ ≤ ∑ p ∈ P, primeWeight P p * (testEnergy A + testEnergy (primePull p C)) := by
        exact Finset.sum_le_sum fun p h => mul_le_mul_of_nonneg_left
          (testCross_le A _ ha (finite_primePull (prime_sign (hp p h)).1 hc))
          (primeWeight_nonneg _ _)
      _ = _ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, primeWeight_sum hne hp,
          one_mul]
  change testEnergy A ≤ _
  linarith only [h]

theorem push_pull_mark (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (C : Test) :
    ∑ p ∈ P, primeWeight P p • primePush p (primePull p C) = orderedMass P 1 * C := by
  funext n
  rw [Finset.sum_apply, Pi.mul_apply, orderedMass, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p h => ?_
  have hp0 := (prime_sign (hp p h)).1
  by_cases hd : p ∣ n
  · obtain ⟨m,rfl⟩ := hd
    rw [Pi.smul_apply, primePush_mul hp0, primePull]
    simp only [smul_neg, neg_neg]
    rw [← mul_smul, primeWeight, mul_inv_rev, mul_comm (OrdinaryLaw.mass p)⁻¹ (realMass P)⁻¹,
      mul_assoc, inv_mul_cancel₀ (OrdinaryLaw.mass_pos hp0).ne', mul_one,
      Complex.real_smul, Complex.ofReal_inv, realMass_cast,
      ite_eq_left (dvd_mul_right p m), orderedMass, one_div]
  · simp [primePush, hd]

theorem marked_jensen (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (C : Test) (hc : (Function.support C).Finite) :
    testEnergy (lower P C) ≤ testCross C (orderedMass P 1 * C) := by
  refine (pull_energy_average hne hp C hc).trans_eq ?_
  rw [← push_pull_mark hp, cross_weighted P C hc]
  refine Finset.sum_congr rfl fun p h => ?_
  rw [testCross_comm C, prime_adjoint (prime_sign (hp p h)).1, testCross_self]

/-- The centering in the two first moments is at the energy of C.
Jensen and the adjoint identity move the conclusions back to A. -/
theorem raising_of_marked_moments (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (A C : Test) (ha : (Function.support A).Finite) (hc : (Function.support C).Finite)
    {e : ℝ}
    (henergy : |testEnergy C - testEnergy (lower P A)| ≤ e)
    (hfirst : |testCross (averagePush P A) C - testEnergy C| ≤ e)
    (hmark : testCross C (orderedMass P 1 * C) ≤ testEnergy C + e) :
    |testEnergy C - testEnergy (lower P A)| +
    |testCross A (lower P C) - testEnergy (lower P A)| +
    max 0 (testEnergy (lower P C) - testEnergy (lower P A)) ≤ 5 * e := by
  have hj := (marked_jensen hne hp C hc).trans hmark
  rw [← averaged_adjoint P hp A C ha hc] at hfirst
  have he := (abs_nonneg _).trans henergy
  have h' := abs_le.mp henergy
  have h'' := abs_le.mp hfirst
  have hx : |testCross A (lower P C) - testEnergy (lower P A)| ≤ 2 * e :=
    abs_le.mpr ⟨by linarith only [h'.1,h''.1],by linarith only [h'.2,h''.2]⟩
  have hy : max 0 (testEnergy (lower P C) - testEnergy (lower P A)) ≤ 2 * e :=
    max_le (by linarith only [he]) (by linarith only [hj,h'.2])
  linarith only [henergy,hx,hy]

end SarnakK.PrimeTransfer
