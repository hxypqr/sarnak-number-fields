module

public import SarnakK.SeedProductMass
public import SarnakK.SeedBounds

/-!
# A resolving period for both prime lists and all products

There is no need for independence of product divisibility tests. The
period can contain repeated factors. Only the individual primes within
each list must be different.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def primeAt (T : Finset (𝓞 K)) (i : 𝓞 K) : Ideal (𝓞 K) :=
  if i ∈ T then Ideal.span {i} else ⊤

def listPeriod (T : Finset (𝓞 K)) := ∏ i ∈ T, Ideal.span ({i} : Set (𝓞 K))

omit [NumberField K] in
theorem listPeriod_le {T : Finset (𝓞 K)} {i : 𝓞 K} (hi : i ∈ T) :
    listPeriod T ≤ Ideal.span {i} := Ideal.prod_le_inf.trans (inf_le hi)

omit [NumberField K] in
theorem listPeriod_ne {T : Finset (𝓞 K)} (h : ∀ i ∈ T, i ≠ 0) : listPeriod T ≠ ⊥ :=
  prod_ne_zero_iff.mpr fun i hi => mt Ideal.span_singleton_eq_bot.mp (h i hi)

variable (D : ProductData K) (η : ProductIndex K → (𝓞 K)ˣ)

def ProductData.period := listPeriod (D.family η) * listPeriod (D.S ∪ D.L)

theorem ProductData.period_ne : D.period η ≠ ⊥ :=
  mul_ne_zero (listPeriod_ne (D.family_ne η)) (listPeriod_ne (fun _ hi => D.nonzero hi))

theorem ProductData.resolves (x : 𝓞 K) (hx : x ∈ D.family η) :
    D.period η ≤ Ideal.span {x} :=
  Ideal.mul_le_left.trans (listPeriod_le hx)

theorem ProductData.prime_le (i : 𝓞 K) : D.period η ≤ primeAt (D.S ∪ D.L) i := by
  unfold primeAt
  split
  next hi => exact Ideal.mul_le_right.trans (listPeriod_le hi)
  next => exact le_top

theorem ProductData.at_prime {i : 𝓞 K} (hi : i ∈ D.S ∪ D.L) :
    (primeAt (D.S ∪ D.L) i).IsPrime := by
  rw [primeAt,ite_eq_left hi]
  exact Ideal.isPrime_of_prime (D.prime i hi)

theorem ProductData.at_coprime {i j : 𝓞 K} (hi : i ∈ D.S ∪ D.L)
    (hj : j ∈ D.S ∪ D.L) (hne : i ≠ j) :
    IsCoprime (primeAt (D.S ∪ D.L) i) (primeAt (D.S ∪ D.L) j) := by
  rw [primeAt,primeAt,ite_eq_left hi,ite_eq_left hj]
  exact prime_ideal_coprime (Ideal.isPrime_of_prime (D.prime i hi)) (D.prime i hi).ne_zero
    (Ideal.isPrime_of_prime (D.prime j hj)) (D.prime j hj).ne_zero
    (fun h => hne (D.inj hi hj h))

theorem ProductData.at_avoid (i : 𝓞 K) (hi : i ∈ D.S) :
    D.a ∉ primeAt (D.S ∪ D.L) i := by
  rw [primeAt,ite_eq_left (mem_union_left _ hi)]
  exact D.avoids i (mem_union_left _ hi)

theorem ProductData.denom_coprime :
    IsCoprime (Ideal.span {D.a}) (⨅ i ∈ D.S, primeAt (D.S ∪ D.L) i) := by
  refine Ideal.isCoprime_biInf (s := D.S) fun i hi => ?_
  rw [primeAt,ite_eq_left (mem_union_left _ hi)]
  have hp := D.prime i (mem_union_left _ hi)
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra hn
  have he := ((Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero).eq_of_le hn le_sup_right
  exact D.avoids _ (mem_union_left _ hi)
    ((Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans he.ge))

def ProductData.actualLabels :
    LabelData D.S (primeAt (D.S ∪ D.L)) D.L (primeAt (D.S ∪ D.L)) (D.family η) id D.m :=
  D.labels η _ _ (fun _ hi => ite_eq_left (mem_union_left _ hi))
    (fun _ hi => ite_eq_left (mem_union_right _ hi))

end SarnakK.Seed
