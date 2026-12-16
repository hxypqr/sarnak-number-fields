module

public import SarnakK.KaiKCramerDivisors
public import SarnakK.KaiKCramerExpand

/-!
# Truncating the Cramér model to a short divisor sum

The exceptional point zero has weight zero. The coefficients away
from zero are the global normalizing constant times a sign.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Cramer
open NumberField Filter LocalFactor PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {Q : ℕ}
local notation "dK" => Module.finrank ℚ K

theorem primeModel_eq (x : 𝓞 K) (Q : ℕ) :
    primeModel K Q x = primeModel K Q 1 * ∏ I ∈ primes K Q, (1 - marked x I) := by
  by_cases hx : ∀ I ∈ primes K Q, x ∉ I
  · have ht : (∏ I ∈ primes K Q, (1 - marked x I)) = 1 :=
      Finset.prod_eq_one fun I hi => by simp [marked,hx I hi]
    rw [ht,mul_one]
    unfold primeModel
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    by_cases h : p.Prime
    · have hq : p ≤ Q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
      have hu := (reduce_unit h x).mpr fun I hi => hx I (mem_primes.mpr ⟨p,⟨h,hq⟩,hi⟩)
      simp [primeModelFactor,h,bad,hu]
    simp [primeModelFactor,h]
  push Not at hx
  obtain ⟨I,hi,hm⟩ := hx
  have hz : (∏ I ∈ primes K Q, (1 - marked x I)) = 0 :=
    Finset.prod_eq_zero hi (by simp [marked,hm])
  obtain ⟨p,⟨hp,hq⟩,hi⟩ := mem_primes.mp hi
  have hn : ¬ IsUnit (reduceMod K p x) := fun h => (reduce_unit hp x).mp h I hi hm
  have hz' : primeModelFactor K x p = 0 := by simp [primeModelFactor,hp,bad,hn]
  rw [hz,mul_zero,primeModel,Finset.prod_eq_zero
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hq)) hz',mul_zero]

theorem primeModel_zero (hQ : 2 ≤ Q) : primeModel K Q 0 = 0 := by
  have hp := Nat.prime_two
  let T := Ideal.span ({((2:ℕ):𝓞 K)} : Set (𝓞 K))
  have hu : T ≠ ⊤ := by
    rw [Ne,← Ideal.absNorm_eq_one_iff]
    unfold T
    rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank]
    exact (one_lt_pow₀ (by decide : 1 < (2:ℕ)) Module.finrank_pos.ne').ne'
  obtain ⟨I,hi,hle⟩ := Ideal.exists_le_maximal T hu
  have hm := (Ideal.span_singleton_le_iff_mem _).mp hle
  have hn : I ≠ ⊥ := by
    intro he
    simp [he] at hm
  have hI : I ∈ primes K Q := mem_primes.mpr
    ⟨2,⟨hp,hQ⟩,(mem_above hp).mpr ⟨Ideal.prime_of_isPrime hn hi.isPrime,hm⟩⟩
  rw [primeModel_eq,Finset.prod_eq_zero hI (by simp [marked]),mul_zero]

def shortWeight (Q k : ℕ) (x : 𝓞 K) : ℝ :=
  if x = 0 then 0 else primeModel K Q 1 * truncation (primes K Q) k (marked x)

theorem short_error (hQ : 2 ≤ Q) (k : ℕ) (x : 𝓞 K) :
    |primeModel K Q x - shortWeight Q k x| ≤
      |primeModel K Q 1| * stratum (primes K Q) k (marked x) := by
  have ht := truncate (primes K Q) k (marked x) (fun I _ => marked_range x I)
  unfold shortWeight
  by_cases hx : x = 0
  · rw [ite_eq_left hx,hx,primeModel_zero hQ,sub_zero,abs_zero]
    rw [hx] at ht
    exact mul_nonneg (abs_nonneg _) ((abs_nonneg _).trans ht)
  rw [ite_eq_right hx,primeModel_eq x,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)

theorem short_divisors (K : Type) [Field K] [NumberField K] (Q k : ℕ) (hQ : 2 ≤ Q) :
    ∃ (F : Finset (Ideal (𝓞 K))) (α : Ideal (𝓞 K) → ℝ),
      (∀ I ∈ F, 0 < I.absNorm ∧ I.absNorm ≤ (Q ^ Module.finrank ℚ K)^k ∧
        |α I| ≤ |primeModel K Q 1|) ∧
      ∀ x : 𝓞 K, shortWeight Q k x =
        if x = 0 then 0 else ∑ I ∈ F, if I ∣ Ideal.span {x} then α I else 0 := by
  let D := (primes K Q).powerset.filter (fun S => S.card < k)
  have hd {S} (h : S ∈ D) := Finset.mem_powerset.mp (Finset.mem_filter.mp h).1
  have hi : Set.InjOn divisor (D : Set (Finset (Ideal (𝓞 K)))) :=
    fun _ h _ h' => divisor_inj (hd h) (hd h')
  let α := fun I : Ideal (𝓞 K) => primeModel K Q 1 * (-1:ℝ)^(Function.invFunOn divisor (D : Set (Finset (Ideal (𝓞 K)))) I).card
  refine ⟨D.image divisor,α,?_,?_⟩
  · intro I hI
    obtain ⟨S,hs,rfl⟩ := Finset.mem_image.mp hI
    refine ⟨divisor_pos (hd hs),(divisor_bound (hd hs)).trans
      (Nat.pow_le_pow_right (pow_pos (by omega : 0 < Q) _) (Finset.mem_filter.mp hs).2.le),?_⟩
    simp [α,abs_mul]
  intro x
  unfold shortWeight
  split
  · rfl
  rw [Finset.sum_image hi,truncation,← Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hs => ?_
  unfold α
  rw [hi.leftInvOn_invFunOn.eq hs,Finset.prod_neg,marked_prod (hd hs)]
  split <;> simp

end SarnakK.PrimeClasses.Kai.Cramer
