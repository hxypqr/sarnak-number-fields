module

public import SarnakK.KaiKCramerPrimes

/-!
# Products of distinct prime ideals in the sieve

Every subset produces one ideal divisor. Containment in all selected
primes is equivalent to divisibility by the product. Unique
factorization prevents different subsets from contributing twice.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Cramer
open NumberField Filter LocalFactor PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p Q : ℕ} {I : Ideal (𝓞 K)}
local notation "dK" => Module.finrank ℚ K

def divisor (S : Finset (Ideal (𝓞 K))) : Ideal (𝓞 K) := ∏ I ∈ S, I

variable {S T : Finset (Ideal (𝓞 K))}

theorem dvd_divisor (hS : ∀ I ∈ S, Prime I) (hi : Prime I) :
    I ∣ divisor S ↔ I ∈ S := by
  refine ⟨fun h => ?_,fun h => Finset.dvd_prod_of_mem (fun J => J) h⟩
  obtain ⟨J,hj,hd⟩ := (hi.dvd_finsetProd_iff (fun J => J)).mp h
  have he : I = J := associated_iff_eq.mp ((hi.dvd_prime_iff_associated (hS J hj)).mp hd)
  exact he.symm ▸ hj

theorem divisor_inj (hS : S ⊆ primes K Q) (hT : T ⊆ primes K Q)
    (h : divisor S = divisor T) : S = T := by
  have hs : ∀ I ∈ S, Prime I := fun _ hi => prime (hS hi)
  have ht : ∀ I ∈ T, Prime I := fun _ hi => prime (hT hi)
  apply Finset.Subset.antisymm
  · intro I hi
    rw [← dvd_divisor ht (hs I hi),← h,dvd_divisor hs (hs I hi)]
    exact hi
  intro I hi
  rw [← dvd_divisor hs (ht I hi),h,dvd_divisor ht (ht I hi)]
  exact hi

theorem divisor_dvd (hS : ∀ I ∈ S, Prime I) {J : Ideal (𝓞 K)} :
    divisor S ∣ J ↔ ∀ I ∈ S, I ∣ J := by
  refine ⟨fun h I hi => dvd_trans (Finset.dvd_prod_of_mem (fun C => C) hi) h,?_⟩
  apply Finset.prod_dvd_of_coprime
  intro I hi M hm hne
  exact prime_ideal_coprime (Ideal.isPrime_of_prime (hS I hi)) (hS I hi).ne_zero
    (Ideal.isPrime_of_prime (hS M hm)) (hS M hm).ne_zero hne

theorem divisor_pos (hS : S ⊆ primes K Q) : 0 < (divisor S).absNorm := by
  rw [divisor,map_prod]
  exact Finset.prod_pos fun _ hi => Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (prime (hS hi)).ne_zero)

theorem divisor_bound (hS : S ⊆ primes K Q) :
    (divisor S).absNorm ≤ (Q^dK)^S.card := by
  rw [divisor,map_prod,← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ hi => norm_le (hS hi))

def marked (x : 𝓞 K) (I : Ideal (𝓞 K)) : ℝ := if x ∈ I then 1 else 0

omit [NumberField K] in
theorem marked_range (x : 𝓞 K) (I : Ideal (𝓞 K)) : marked x I ∈ Set.Icc (0:ℝ) 1 := by
  unfold marked
  split <;> simp

theorem marked_prod (hS : S ⊆ primes K Q) (x : 𝓞 K) :
    (∏ I ∈ S, marked x I) = if divisor S ∣ Ideal.span {x} then 1 else 0 := by
  have he : divisor S ∣ Ideal.span {x} ↔ ∀ I ∈ S, x ∈ I := by
    rw [divisor_dvd (fun _ hi => prime (hS hi))]
    simp only [Ideal.dvd_span_singleton]
  by_cases hx : divisor S ∣ Ideal.span {x}
  · rw [ite_eq_left hx]
    exact Finset.prod_eq_one fun I hi => ite_eq_left (he.mp hx I hi)
  rw [ite_eq_right hx]
  rw [he] at hx
  push Not at hx
  obtain ⟨I,hi,hm⟩ := hx
  exact Finset.prod_eq_zero hi (ite_eq_right hm)

theorem above_card (hp : p.Prime) : (above K p).card ≤ dK := by
  have hd : divisor (above K p) ∣ Ideal.span {(p:𝓞 K)} :=
    (divisor_dvd (fun _ hi => ((mem_above hp).mp hi).1)).mpr
      fun _ hi => Ideal.dvd_span_singleton.mpr ((mem_above hp).mp hi).2
  have hh := Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd)
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank,divisor,map_prod] at hh
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  refine le_trans ?_ (Nat.le_of_dvd (pow_pos hp.pos _) hh)
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun _ hi => (above_norm hp hi).1)

end SarnakK.PrimeClasses.Kai.Cramer
