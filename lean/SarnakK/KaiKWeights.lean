module

public import SarnakK.KaiKMain

/-!
# The three arithmetic weights in terms of prime-ideal valuations
-/

@[expose] public section
noncomputable section
namespace SarnakK
open UniqueFactorizationMonoid
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K] {x : 𝓞 K} {P : Ideal (𝓞 K)}

omit [NumberField K] in
private theorem nonzero_span (hx : x ≠ 0) : Ideal.span {x} ≠ 0 := by
  rw [Ne,Ideal.zero_eq_bot,Ideal.span_singleton_eq_bot]
  exact hx

/-- The finite support used below is exactly the set of prime ideals
that divide the nonzero principal ideal, including nonprincipal primes. -/
theorem principal_support (hx : x ≠ 0) :
    P ∈ (principalFactors x).toFinset ↔ Prime P ∧ x ∈ P := by
  rw [Multiset.mem_toFinset,principalFactors,mem_normalizedFactors_iff (nonzero_span hx),
    Ideal.dvd_span_singleton]

theorem weight_liouville_formula (hx : x ≠ 0) :
    weight .liouville x = (-1 : ℝ) ^
      (∑ P ∈ (principalFactors x).toFinset, multiplicity P (Ideal.span {x})) := by
  have he : (∑ P ∈ (principalFactors x).toFinset, multiplicity P (Ideal.span {x})) =
      (principalFactors x).card := by
    refine Eq.trans ?_ (Multiset.toFinset_sum_count_eq _)
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [multiplicity_eq_count_normalizedFactors ((principal_support hx).mp hP).1.irreducible
      (nonzero_span hx),normalize_eq]
    rfl
  simp [weight,hx,he]

theorem prime_power_count (hx : x ≠ 0) (hp : Prime P) (k : ℕ) :
    x ∈ P^k ↔ k ≤ (principalFactors x).count P := by
  rw [← Ideal.dvd_span_singleton,pow_dvd_iff_le_emultiplicity,
    emultiplicity_eq_count_normalizedFactors hp.irreducible (nonzero_span hx),
    normalize_eq,ENat.natCast_le_natCast]
  rfl

/-- The mask in the Möbius weight is the square-divisor product in the
manuscript. Outside the support every local factor would be one. -/
theorem weight_mobius_formula (hx : x ≠ 0) :
    weight .mobius x = weight .liouville x *
      ∏ P ∈ (principalFactors x).toFinset, (1 - if x ∈ P^2 then (1:ℝ) else 0) := by
  let S := (principalFactors x).toFinset
  by_cases h : (principalFactors x).Nodup
  · have ht : (∏ P ∈ S, (1 - if x ∈ P^2 then (1:ℝ) else 0)) = 1 := by
      refine Finset.prod_eq_one fun P hP => ?_
      have hp := ((principal_support hx).mp hP).1
      have hn : x ∉ P^2 := mt (prime_power_count hx hp 2).mp
        (not_le.mpr (Nat.lt_succ_of_le (Multiset.nodup_iff_count_le_one.mp h P)))
      rw [ite_eq_right hn,sub_zero]
    rw [ht,mul_one]
    simp [weight,hx,h]
  have ht : (∏ P ∈ S, (1 - if x ∈ P^2 then (1:ℝ) else 0)) = 0 := by
    obtain ⟨P,hP⟩ := not_forall.mp (mt Multiset.nodup_iff_count_le_one.mpr h)
    have h₂ : 2 ≤ (principalFactors x).count P := by omega
    have hm : P ∈ S := Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega))
    refine Finset.prod_eq_zero hm ?_
    rw [ite_eq_left ((prime_power_count hx ((principal_support hx).mp hm).1 2).mpr h₂),sub_self]
  rw [ht,mul_zero]
  simp [weight,hx,h]

/-- A prime power contributes the logarithm of the prime-ideal norm,
with no multiplicity factor in the logarithm. -/
theorem principalMangoldt_of_prime_power (hp : Prime P) {k : ℕ} (hk : 0 < k)
    (h : Ideal.span {x} = P^k) :
    principalMangoldt x = Real.log (P.absNorm:ℝ) := by
  have hx : x ≠ 0 := by
    intro he
    exact (pow_ne_zero k hp.ne_zero) (h.symm.trans (Ideal.span_singleton_eq_bot.mpr he))
  simp [principalMangoldt,hx,principalFactors,h,normalizedFactors_pow,
    normalizedFactors_irreducible hp.irreducible,Multiset.nsmul_singleton,
    Multiset.toFinset_replicate,hk.ne']

/-- The von Mangoldt weight used in the simultaneous estimate vanishes
precisely outside positive prime powers, including units and zero. -/
theorem principalMangoldt_support :
    principalMangoldt x ≠ 0 ↔
      ∃ P : Ideal (𝓞 K), Prime P ∧ ∃ k : ℕ, 0 < k ∧ Ideal.span {x} = P^k := by
  constructor
  · intro h
    have hx : x ≠ 0 := by
      rintro rfl
      exact h (by simp [principalMangoldt])
    have hc : (principalFactors x).toFinset.card = 1 := by
      by_contra hn
      exact h (by simp [principalMangoldt,hx,hn])
    obtain ⟨P,hP⟩ := Finset.card_eq_one.mp hc
    have hp := ((principal_support hx).mp (show P ∈ (principalFactors x).toFinset by
      rw [hP]; simp)).1
    obtain ⟨hk,he⟩ := (Multiset.toFinset_eq_singleton_iff _ _).mp hP
    rw [Multiset.nsmul_singleton] at he
    refine ⟨P,hp,_,Nat.pos_of_ne_zero hk,?_⟩
    have hprod : (principalFactors x).prod = Ideal.span {x} :=
      Ideal.prod_normalizedFactors_eq_self (nonzero_span hx)
    exact hprod.symm.trans ((congrArg Multiset.prod he).trans (Multiset.prod_replicate _ _))
  rintro ⟨P,hp,k,hk,h⟩
  have h₀ := mt Ideal.absNorm_eq_zero_iff.mp (show P ≠ ⊥ from hp.ne_zero)
  have h₁ := mt Ideal.absNorm_eq_one_iff.mp (Ideal.isPrime_of_prime hp).ne_top
  rw [principalMangoldt_of_prime_power hp hk h]
  exact (Real.log_pos (by exact_mod_cast (show 1 < P.absNorm by omega))).ne'

end SarnakK
