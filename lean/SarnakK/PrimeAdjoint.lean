module

public import SarnakK.TestEnergy
public import SarnakK.HarmonicDilation

/-!
# Adjoint of a prime dilation on the harmonic lattice

The sign belongs to the operator. A prime push multiplies a value by
the ideal norm and extends it by zero. The harmonic denominator cancels
this factor under reindexing, including at zero.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def primePull (p : 𝓞 K) (A : Test) (m : 𝓞 K) : ℂ := -A (p * m)

def primePush (p : 𝓞 K) (A : Test) (n : 𝓞 K) : ℂ :=
  if p ∣ n then -(OrdinaryLaw.mass p • A (quotient p n)) else 0

theorem primePush_mul {p : 𝓞 K} (hp : p ≠ 0) (A : Test) (m : 𝓞 K) :
    primePush p A (p * m) = -(OrdinaryLaw.mass p • A m) := by
  rw [primePush, ite_eq_left (dvd_mul_right _ _), quotient_mul hp]

theorem finite_primePush {p : 𝓞 K} (hp : p ≠ 0) {A : Test}
    (ha : (Function.support A).Finite) : (Function.support (primePush p A)).Finite := by
  apply (ha.image (fun m => p * m)).subset
  intro n hn
  change primePush p A n ≠ 0 at hn
  by_cases h : p ∣ n
  · obtain ⟨m,rfl⟩ := h
    exact ⟨m, fun hz => hn (by rw [primePush_mul hp, show A m = 0 from hz, smul_zero,neg_zero]),rfl⟩
  · exact (hn (by rw [primePush,ite_eq_right h])).elim

omit [NumberField K] in
theorem finite_primePull {p : 𝓞 K} (hp : p ≠ 0) {A : Test}
    (ha : (Function.support A).Finite) : (Function.support (primePull p A)).Finite := by
  apply (ha.image (quotient p)).subset
  intro m hm
  change -A (p*m) ≠ 0 at hm
  exact ⟨p*m, fun hz => hm (by rw [show A (p*m) = 0 from hz, neg_zero]),quotient_mul hp m⟩

theorem testCross_comm (A B : Test) : testCross A B = testCross B A := by
  unfold testCross
  exact tsum_congr fun n => by rw [mul_comm (A n).re, mul_comm (A n).im]

theorem testCross_self (A : Test) : testCross A A = testEnergy A := by
  simp only [testEnergy, testCross, Complex.sq_norm, Complex.normSq_apply]

theorem testCross_scale (A B : Test) (c : ℝ) : testCross A (c • B) = c * testCross A B := by
  unfold testCross
  rw [← tsum_mul_left]
  refine tsum_congr fun n => ?_
  simp only [Pi.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  ring

theorem prime_adjoint {p : 𝓞 K} (hp : p ≠ 0) (A C : Test) :
    testCross (primePush p A) C = testCross A (primePull p C) := by
  let f (n : 𝓞 K) := ((primePush p A n).re * (C n).re + (primePush p A n).im * (C n).im) /
    OrdinaryLaw.mass n
  have hi : Function.Injective (fun m : 𝓞 K => p * m) := fun _ _ h => mul_left_cancel₀ hp h
  have hs : Function.support f ⊆ Set.range (fun m => p * m) := by
    intro n hn
    by_cases h : p ∣ n
    · obtain ⟨m,rfl⟩ := h
      exact ⟨m,rfl⟩
    · exact (hn (by simp [f, primePush, h])).elim
  change (∑' n, f n) = _
  rw [← hi.tsum_eq hs]
  unfold testCross
  refine tsum_congr fun m => ?_
  change f (p*m) = ((A m).re * (primePull p C m).re +
    (A m).im * (primePull p C m).im) / OrdinaryLaw.mass m
  unfold f
  rw [primePush_mul hp, OrdinaryLaw.mass_mul]
  simp only [primePull, Complex.neg_re, Complex.neg_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  rw [show -(OrdinaryLaw.mass p * (A m).re) * (C (p*m)).re +
      -(OrdinaryLaw.mass p * (A m).im) * (C (p*m)).im =
      OrdinaryLaw.mass p * ((A m).re * -(C (p*m)).re + (A m).im * -(C (p*m)).im) by ring]
  exact mul_div_mul_left _ _ (OrdinaryLaw.mass_pos hp).ne'

theorem primePush_diagonal {p : 𝓞 K} (hp : p ≠ 0) (A : Test) :
    testEnergy (primePush p A) = OrdinaryLaw.mass p * testEnergy A := by
  have h : primePull p (primePush p A) = OrdinaryLaw.mass p • A := by
    funext m
    rw [primePull, primePush_mul hp, neg_neg, Pi.smul_apply]
  rw [← testCross_self, prime_adjoint hp, h, testCross_scale, testCross_self]

theorem pull_push_commute {p q : 𝓞 K} (hp : Prime (Ideal.span {p}))
    (hq : Prime (Ideal.span {q})) (hne : Ideal.span {q} ≠ Ideal.span {p}) (A : Test) :
    primePull p (primePush q A) = primePush q (primePull p A) := by
  have hq' := Ideal.isPrime_of_prime hq
  have hout : p ∉ Ideal.span {q} := by
    intro h
    exact hne (((Ideal.isPrime_of_prime hp).isMaximal_of_ne_bot hp.ne_zero).eq_of_le
      hq'.ne_top ((Ideal.span_singleton_le_iff_mem _).mpr h)).symm
  funext m
  by_cases h : q ∣ m
  · obtain ⟨n,rfl⟩ := h
    have hq0 := (prime_sign hq).1
    rw [primePull, mul_left_comm p q, primePush_mul hq0, primePush_mul hq0,
      primePull, smul_neg]
  · have h' : ¬q ∣ p*m := fun ht => h (Ideal.mem_span_singleton.mp
      ((hq'.mem_or_mem (Ideal.mem_span_singleton.mpr ht)).resolve_left hout))
    simp [primePull, primePush, h, h']

/-- Pairing two distinct prime lifts removes both ideal norm factors. -/
theorem primePush_off_diagonal {p q : 𝓞 K} (hp : Prime (Ideal.span {p}))
    (hq : Prime (Ideal.span {q})) (hne : Ideal.span {q} ≠ Ideal.span {p}) (A : Test) :
    testCross (primePush p A) (primePush q A) = testCross (primePull q A) (primePull p A) := by
  rw [prime_adjoint (prime_sign hp).1, pull_push_commute hp hq hne, testCross_comm,
    prime_adjoint (prime_sign hq).1, testCross_comm]

end SarnakK.PrimeTransfer
