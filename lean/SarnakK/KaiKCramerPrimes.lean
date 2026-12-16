module

public import SarnakK.KaiKWeights
public import SarnakK.KaiKSieveLog
public import SarnakK.BoxMarkCounts
public import SarnakK.MixedKKaiCutoff

/-!
# The Cramér model as an ideal sieve

The local factor at a rational prime forbids exactly the prime ideals
above it, including ramified and nonprincipal prime ideals. Different
rational primes give disjoint sets.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Cramer
open NumberField Filter LocalFactor PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p q Q : ℕ} {I J : Ideal (𝓞 K)}
local notation "dK" => Module.finrank ℚ K

def above (K : Type) [Field K] [NumberField K] (p : ℕ) : Finset (Ideal (𝓞 K)) :=
  (principalFactors (p:𝓞 K)).toFinset

theorem mem_above (hp : p.Prime) :
    I ∈ above K p ↔ Prime I ∧ (p:𝓞 K) ∈ I :=
  principal_support (Nat.cast_ne_zero.mpr hp.ne_zero)

theorem above_norm (hp : p.Prime) (hi : I ∈ above K p) :
    p ≤ I.absNorm ∧ I.absNorm ≤ p^dK := by
  obtain ⟨hi,hp'⟩ := (mem_above hp).mp hi
  have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hp')
  rw [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hd
  refine ⟨?_,Nat.le_of_dvd (pow_pos hp.pos _) hd⟩
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow hp).mp hd
  have h₁ := mt Ideal.absNorm_eq_one_iff.mp (Ideal.isPrime_of_prime hi).ne_top
  rw [hk] at h₁ ⊢
  exact Nat.le_self_pow (fun h => h₁ (by rw [h,pow_zero])) _

theorem above_disjoint (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    Disjoint (above K p) (above K q) := by
  apply Finset.disjoint_left.mpr
  intro I hi hj
  have hd (m : ℕ) (hm : (m:𝓞 K) ∈ I) : I.absNorm ∣ m ^ dK := by
    have h := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hm)
    rwa [Ideal.absNorm_span_natCast,RingOfIntegers.rank] at h
  have hc := ((Nat.coprime_primes hp hq).mpr hne).pow dK dK
  have hu := Nat.dvd_one.mp (hc.gcd_eq_one ▸ (show I.absNorm ∣ Nat.gcd (p^dK) (q^dK) from Nat.dvd_gcd (hd p ((mem_above hp).mp hi).2) (hd q ((mem_above hq).mp hj).2)))
  exact hp.one_lt.not_ge ((above_norm hp hi).1.trans_eq hu)

theorem reduce_unit (hp : p.Prime) (x : 𝓞 K) :
    IsUnit (reduceMod K p x) ↔ ∀ I ∈ above K p, x ∉ I := by
  let T := Ideal.span ({(p:𝓞 K)} : Set (𝓞 K))
  constructor
  · intro hx I hi hm
    obtain ⟨hi,hp'⟩ := (mem_above hp).mp hi
    obtain ⟨u,hu⟩ := isUnit_iff_exists_inv.mp hx
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective u
    have hle : T ≤ I := (Ideal.span_singleton_le_iff_mem _).mpr hp'
    have ht : x*y-1 ∈ T := by
      rw [← Ideal.Quotient.eq_zero_iff_mem,map_sub,map_mul,map_one]
      exact sub_eq_zero.mpr hu
    have he := I.sub_mem (I.mul_mem_right y hm) (hle ht)
    rw [sub_sub_cancel] at he
    exact (Ideal.isPrime_of_prime hi).ne_top ((Ideal.eq_top_iff_one _).mpr he)
  intro h
  have ht : Ideal.span {x} ⊔ T = ⊤ := by
    by_contra hn
    obtain ⟨I,hi,hle⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨hx,hp'⟩ := sup_le_iff.mp hle
    have hm : (p:𝓞 K) ∈ I := (Ideal.span_singleton_le_iff_mem _).mp hp'
    have hne : I ≠ ⊥ := by
      intro he
      exact (Nat.cast_ne_zero.mpr hp.ne_zero : (p:𝓞 K) ≠ 0)
        (by simpa [he] using hm)
    exact h I ((mem_above hp).mpr ⟨Ideal.prime_of_isPrime hne hi.isPrime,hm⟩)
      ((Ideal.span_singleton_le_iff_mem _).mp hx)
  have hone : (1:𝓞 K) ∈ Ideal.span {x} ⊔ T := by rw [ht]; trivial
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hone
  obtain ⟨y,rfl⟩ := Ideal.mem_span_singleton.mp ha
  refine isUnit_iff_exists_inv.mpr ⟨reduceMod K p y,?_⟩
  have he := congrArg (Ideal.Quotient.mk T) hab
  rw [map_add,map_mul,map_one,Ideal.Quotient.eq_zero_iff_mem.mpr hb,add_zero] at he
  exact he

def below (Q : ℕ) := (Finset.range (Q+1)).filter Nat.Prime

theorem mem_below : p ∈ below Q ↔ p.Prime ∧ p ≤ Q := by
  simp [below,and_comm]

def primes (K : Type) [Field K] [NumberField K] (Q : ℕ) : Finset (Ideal (𝓞 K)) :=
  (below Q).biUnion (above K)

theorem mem_primes : I ∈ primes K Q ↔ ∃ p, (p.Prime ∧ p ≤ Q) ∧ I ∈ above K p := by
  simp only [primes,Finset.mem_biUnion,mem_below]

theorem prime (h : I ∈ primes K Q) : Prime I := by
  obtain ⟨p,⟨hp,_⟩,hi⟩ := mem_primes.mp h
  exact ((mem_above hp).mp hi).1

theorem norm_le (h : I ∈ primes K Q) : I.absNorm ≤ Q^dK := by
  obtain ⟨p,⟨hp,hp'⟩,hi⟩ := mem_primes.mp h
  exact (above_norm hp hi).2.trans (Nat.pow_le_pow_left hp' _)

end SarnakK.PrimeClasses.Kai.Cramer
