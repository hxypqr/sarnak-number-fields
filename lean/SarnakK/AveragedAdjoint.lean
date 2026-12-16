module

public import SarnakK.PrimeAdjoint

/-!
# Weighted adjoint and the exact diagonal remainder

Expanding the two squares on the same prime pairs cancels all terms
indexed by distinct prime ideals. The remaining diagonal of the push
can be large, so this identity alone does not give a raising test.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def primeWeight (P : Finset (𝓞 K)) (p : 𝓞 K) : ℝ :=
  (realMass P * OrdinaryLaw.mass p)⁻¹

def averagePush (P : Finset (𝓞 K)) (A : Test) : Test :=
  ∑ p ∈ P, primeWeight P p • primePush p A

theorem lower_eq_weighted (P : Finset (𝓞 K)) (A : Test) :
    lower P A = ∑ p ∈ P, primeWeight P p • primePull p A := by
  funext m
  rw [lower, Finset.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Pi.smul_apply, Complex.real_smul, primeWeight, Complex.ofReal_inv, Complex.ofReal_mul,
    realMass_cast, OrdinaryLaw.mass, Complex.ofReal_natCast, primePull, normN, div_eq_mul_inv,
    mul_comm (-A (p*m))]

private theorem cross_window (A B : Test) (ha : (Function.support A).Finite) :
    testCross A B = ∑ n ∈ ha.toFinset,
      ((A n).re * (B n).re + (A n).im * (B n).im) / OrdinaryLaw.mass n := by
  unfold testCross OrdinaryLaw.mass
  refine tsum_eq_sum fun n hn => ?_
  have hz : A n = 0 := by
    by_contra h
    exact hn (ha.mem_toFinset.mpr h)
  simp [hz]

theorem cross_weighted (P : Finset (𝓞 K)) (A : Test) (ha : (Function.support A).Finite)
    (w : 𝓞 K → ℝ) (B : 𝓞 K → Test) :
    testCross A (∑ p ∈ P, w p • B p) = ∑ p ∈ P, w p * testCross A (B p) := by
  simp only [← testCross_scale]
  simp only [cross_window A _ ha]
  rw [Finset.sum_comm (s := P)]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Finset.sum_apply, Complex.re_sum, Complex.im_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, Finset.sum_div]

theorem averaged_adjoint (P : Finset (𝓞 K)) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (A C : Test) (ha : (Function.support A).Finite) (hc : (Function.support C).Finite) :
    testCross A (lower P C) = testCross (averagePush P A) C := by
  rw [lower_eq_weighted, testCross_comm (averagePush P A), averagePush,
    cross_weighted P A ha, cross_weighted P C hc]
  refine Finset.sum_congr rfl fun p h => ?_
  rw [testCross_comm C, prime_adjoint (prime_sign (hp p h)).1]

omit [NumberField K] in
private theorem finite_weighted (P : Finset (𝓞 K)) (w : 𝓞 K → ℝ) (B : 𝓞 K → Test)
    (hB : ∀ p ∈ P, (Function.support (B p)).Finite) :
    (Function.support (∑ p ∈ P, w p • B p)).Finite := by
  apply (P.finite_toSet.biUnion (t := fun p => Function.support (B p)) hB).subset
  intro n hn
  change (∑ p ∈ P, w p • B p) n ≠ 0 at hn
  by_contra h
  apply hn
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hz : B p n = 0 := by
    by_contra hne
    exact h (Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,hne⟩⟩)
  rw [Pi.smul_apply, hz, smul_zero]

theorem energy_weighted (P : Finset (𝓞 K)) (w : 𝓞 K → ℝ) (B : 𝓞 K → Test)
    (hB : ∀ p ∈ P, (Function.support (B p)).Finite) :
    testEnergy (∑ p ∈ P, w p • B p) =
      ∑ p ∈ P, w p * ∑ q ∈ P, w q * testCross (B p) (B q) := by
  rw [← testCross_self, cross_weighted P _ (finite_weighted P w B hB)]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [testCross_comm _ (B p), cross_weighted P _ (hB p hp)]

theorem push_energy_difference (P : Finset (𝓞 K))
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (A : Test) (ha : (Function.support A).Finite) :
    testEnergy (averagePush P A) - testEnergy (lower P A) =
      ∑ p ∈ P, primeWeight P p ^ 2 *
        (OrdinaryLaw.mass p * testEnergy A - testEnergy (primePull p A)) := by
  have hf (p : 𝓞 K) (h : p ∈ P) := finite_primePush (prime_sign (hp p h)).1 ha
  have hg (p : 𝓞 K) (h : p ∈ P) := finite_primePull (prime_sign (hp p h)).1 ha
  rw [averagePush, lower_eq_weighted,
    energy_weighted P _ (fun p => primePush p A) hf,
    energy_weighted P _ (fun p => primePull p A) hg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p h => ?_
  rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem p h]
  · rw [testCross_self, testCross_self, primePush_diagonal (prime_sign (hp p h)).1]
    ring
  · intro q hq hne
    have hd : Ideal.span {q} ≠ Ideal.span {p} := fun heq => hne (hi hq h heq)
    rw [primePush_off_diagonal (hp p h) (hp q hq) hd,
      testCross_comm (primePull q A), sub_self]

end SarnakK.PrimeTransfer
