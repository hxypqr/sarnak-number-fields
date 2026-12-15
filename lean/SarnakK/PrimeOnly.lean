module

public import SarnakK.PrimeBounds
public import SarnakK.PrimeTransfer

/-!
# Exact domination of a uniform prime average

Use a constant lower bound for log N on the selected prime elements.
The amplitude is zero away from those elements, including at all proper
prime powers. Its majorant is the full principal von Mangoldt weight.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open UniqueFactorizationMonoid
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]

theorem principalMangoldt_prime {p : 𝓞 K} (hp : Prime (Ideal.span ({p} : Set (𝓞 K)))) :
    principalMangoldt p = Real.log (Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) : ℝ) := by
  simp [principalMangoldt, principalFactors, (PrimeTransfer.prime_sign hp).1,
    normalizedFactors_irreducible hp.irreducible]

def primeOnly (T : Finset (𝓞 K)) (l : ℝ) (u : 𝓞 K → ℂ) (p : 𝓞 K) : ℂ :=
  if p ∈ T then (l : ℂ) * u p else 0

theorem primeOnly_le (T : Finset (𝓞 K)) (hT : ∀ p ∈ T, Prime (Ideal.span ({p} : Set (𝓞 K))))
    {l : ℝ} (hl : 0 < l)
    (hlog : ∀ p ∈ T, l ≤ Real.log (Ideal.absNorm (Ideal.span ({p} : Set (𝓞 K))) : ℝ))
    (u : 𝓞 K → ℂ) (hu : ∀ p ∈ T, ‖u p‖ ≤ 1) (p : 𝓞 K) :
    ‖primeOnly T l u p‖ ≤ principalMangoldt p := by
  by_cases hp : p ∈ T
  · rw [primeOnly, ite_eq_left hp, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hl, principalMangoldt_prime (hT p hp)]
    exact (mul_le_of_le_one_right hl.le (hu p hp)).trans (hlog p hp)
  · rw [primeOnly, ite_eq_right hp, norm_zero]
    exact principalMangoldt_nonneg _

/-- The factor is uniform in the amplitude and all the horizontal words.
Its upper bound only requires a lower bound on the number of selected
primes, the size of the horizontal box, and the minimum log norm. -/
theorem prime_only_reweight (T A B : Finset (𝓞 K)) (hsub : T ⊆ A)
    (ht : 0 < T.card) (hb : 0 < B.card) {H : ℕ} (hH : 0 < H)
    {l C : ℝ} (hl : 0 < l)
    (hscale : ((H : ℝ) ^ Module.finrank ℚ K) ^ 2 ≤ C * ((T.card : ℝ) * B.card * l)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ C ∧ ∀ (u : 𝓞 K → ℂ) (F : 𝓞 K → 𝓞 K → ℂ),
      (𝔼 p ∈ T, u p * 𝔼 x ∈ B, F p x) =
        (c : ℂ) * ((∑ p ∈ A, primeOnly T l u p * ∑ x ∈ B, F p x) /
          ((H : ℂ) ^ Module.finrank ℚ K) ^ 2) := by
  refine ⟨((H : ℝ) ^ Module.finrank ℚ K) ^ 2 / ((T.card : ℝ) * B.card * l),
    by positivity, (div_le_iff₀ (by positivity)).mpr hscale, fun u F => ?_⟩
  have he : (∑ p ∈ A, primeOnly T l u p * ∑ x ∈ B, F p x) =
      (l : ℂ) * ∑ p ∈ T, u p * ∑ x ∈ B, F p x := by
    rw [← Finset.sum_subset (f := fun p => primeOnly T l u p * ∑ x ∈ B, F p x)
      hsub (fun p _ hp => by rw [primeOnly, ite_eq_right hp, zero_mul]), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [primeOnly, ite_eq_left hp, mul_assoc]
  rw [he]
  simp only [Finset.expect_eq_sum_div_card, ← mul_div_assoc, ← Finset.sum_div,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hh : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hll : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have htt : (T.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hbb : (B.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  field_simp

end SarnakK
