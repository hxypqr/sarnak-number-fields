module

public import SarnakK.MixedKKaiIdeal

/-!
# The ideal von Mangoldt weight and its divisor sum
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan
open Filter Topology NumberField MeasureTheory KaiForms PrimeTransfer LocalFactor
open Hecke IsDedekindDomain UniqueFactorizationMonoid
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "IdlK" => Ideal (𝓞 K)


variable {C D I : Ideal (𝓞 K)} {X : ℕ}

def lambda (C : IdlK) : ℝ :=
  if (support C).card = 1 then ∑ P ∈ support C, Real.log (P.absNorm:ℝ) else 0

theorem lambda_principal {x : 𝓞 K} (hx : x ≠ 0) :
    lambda (Ideal.span {x}) = principalMangoldt x := by
  rw [principalMangoldt,ite_eq_right hx]
  rfl

theorem power_factors (q : PrimeIndex K) :
    normalizedFactors (powerIdeal q) = Multiset.replicate (q.2+1) q.1.asIdeal := by
  rw [powerIdeal,normalizedFactors_pow,
    normalizedFactors_irreducible q.1.prime.irreducible,normalize_eq,Multiset.nsmul_singleton]

theorem power_support (q : PrimeIndex K) : support (powerIdeal q) = {q.1.asIdeal} := by
  rw [support,power_factors,Multiset.toFinset_replicate,ite_eq_right (Nat.succ_ne_zero _)]

theorem power_injective : Function.Injective (powerIdeal (K:=K)) := by
  intro p q h
  have hs := congrArg support h
  rw [power_support,power_support,Finset.singleton_inj] at hs
  have hc := congrArg (fun I => (normalizedFactors I).card) h
  simp only [power_factors,Multiset.card_replicate,Nat.add_right_cancel_iff] at hc
  exact Prod.ext (HeightOneSpectrum.ext_iff.mpr hs) hc

theorem lambda_power (q : PrimeIndex K) : lambda (powerIdeal q) = powerLog q := by
  rw [lambda,power_support,ite_eq_left (Finset.card_singleton _),Finset.sum_singleton]
  rfl

theorem lambda_supported (hC : C ≠ 0) (hl : lambda C ≠ 0) :
    ∃ q : PrimeIndex K, powerIdeal q = C := by
  have hc : (support C).card = 1 := by
    by_contra h
    exact hl (ite_eq_right h)
  obtain ⟨P,hP⟩ := Finset.card_eq_one.mp hc
  have hp := ((support_iff hC).mp (show P ∈ support C by rw [hP]; simp)).1
  obtain ⟨hn,he⟩ := (Multiset.toFinset_eq_singleton_iff _ _).mp hP
  rw [Multiset.nsmul_singleton] at he
  refine ⟨(⟨P,Ideal.isPrime_of_prime hp,hp.ne_zero⟩,(normalizedFactors C).card-1),?_⟩
  change P^((normalizedFactors C).card-1+1) = C
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)]
  exact ((congrArg Multiset.prod he).trans (Multiset.prod_replicate _ _)).symm.trans
    (Ideal.prod_normalizedFactors_eq_self hC)

theorem lambda_nonneg {C : IdlK} (hC : C ≠ 0) : 0 ≤ lambda C := by
  by_cases h : lambda C = 0
  · exact h.ge
  obtain ⟨q,rfl⟩ := lambda_supported hC h
  rw [lambda_power]
  exact Real.log_nonneg (by exact_mod_cast norm_pos q.1.prime.ne_zero)

theorem lambda_sum (hC : C ≠ 0) :
    (∑ I ∈ divisors C, lambda I) = Real.log (C.absNorm:ℝ) := by
  let Q := (divisors C).preimage powerIdeal power_injective.injOn
  have hq (q : PrimeIndex K) : q ∈ Q ↔ powerIdeal q ∣ C :=
    Finset.mem_preimage.trans (mem_divisors hC)
  have hs : HasSum (divisorLog C) (∑ q ∈ Q, divisorLog C q) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro q hn
    exact ite_eq_right (mt (hq q).mpr hn)
  have he := hs.unique (sum_divisorLog hC)
  have hh : Q.image powerIdeal ⊆ divisors C := by
    intro I hi
    obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_preimage.mp hq'
  have hz (I : IdlK) (hi : I ∈ divisors C) (hn : I ∉ Q.image powerIdeal) :
      lambda I = 0 := by
    by_contra hl
    obtain ⟨q,rfl⟩ := lambda_supported (ne_zero_of_dvd_ne_zero hC
      ((mem_divisors hC).mp hi)) hl
    exact hn (Finset.mem_image.mpr ⟨q,Finset.mem_preimage.mpr hi,rfl⟩)
  rw [← Finset.sum_subset hh hz,Finset.sum_image power_injective.injOn,← he]
  refine Finset.sum_congr rfl fun q h => ?_
  rw [divisorLog,ite_eq_left ((hq q).mp h),lambda_power]

theorem lambda_le (hC : C ≠ 0) : lambda C ≤ Real.log (C.absNorm:ℝ) := by
  rw [← lambda_sum hC]
  exact Finset.single_le_sum (f:=lambda) (fun _ h => lambda_nonneg
    (ne_zero_of_dvd_ne_zero hC ((mem_divisors hC).mp h))) ((mem_divisors hC).mpr dvd_rfl)

end SarnakK.PrimeClasses.Kai.Vaughan
