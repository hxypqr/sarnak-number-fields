module

public import SarnakK.SeedLabels

/-!
# Actual products of small primes with one large prime

The large-prime set may depend on the small-prime subset. A unit
chosen after the product is formed does not change either label.
Distinctness is tested at the level of prime ideals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

abbrev ProductIndex (K : Type) [Field K] [NumberField K] :=
  Σ _ : Finset (𝓞 K), 𝓞 K

structure ProductData (K : Type) [Field K] [NumberField K] where
  a : 𝓞 K
  nz : a ≠ 0
  S : Finset (𝓞 K)
  L : Finset (𝓞 K)
  R : Finset (𝓞 K) → Finset (𝓞 K)
  m : ℕ
  cover : ∀ F ∈ S.powersetCard m, R F ⊆ L
  disjoint : Disjoint S L
  prime : ∀ i ∈ S ∪ L, Prime (Ideal.span {i})
  inj : Set.InjOn (fun i : 𝓞 K => Ideal.span ({i} : Set (𝓞 K))) ↑(S ∪ L)
  avoids : ∀ i ∈ S ∪ L, a ∉ Ideal.span {i}

variable (D : ProductData K)

def ProductData.pairs : Finset (ProductIndex K) := (D.S.powersetCard D.m).sigma D.R

def ProductData.raw (u : ProductIndex K) := D.a * ((∏ i ∈ u.1, i) * u.2)

def ProductData.value (η : ProductIndex K → (𝓞 K)ˣ) (u : ProductIndex K) : 𝓞 K :=
  (η u : 𝓞 K) * D.raw u

def ProductData.family (η : ProductIndex K → (𝓞 K)ˣ) : Finset (𝓞 K) :=
  D.pairs.image (D.value η)

theorem ProductData.pair {u : ProductIndex K} (hu : u ∈ D.pairs) :
    u.1 ⊆ D.S ∧ u.1.card = D.m ∧ u.2 ∈ D.L := by
  obtain ⟨h,h'⟩ := mem_sigma.mp hu
  exact ⟨(mem_powersetCard.mp h).1,(mem_powersetCard.mp h).2,D.cover _ h h'⟩

theorem ProductData.distinct {i j : 𝓞 K} (hi : i ∈ D.S ∪ D.L) (hj : j ∈ D.S ∪ D.L) :
    j ∈ Ideal.span {i} ↔ i = j := by
  constructor
  · intro h
    have hh := D.prime j hj
    have hm := (Ideal.isPrime_of_prime hh).isMaximal hh.ne_zero
    have hs : Ideal.span {j} ≤ Ideal.span {i} := Ideal.span_singleton_le_span_singleton.mpr (Ideal.mem_span_singleton.mp h)
    exact D.inj hi hj (hm.eq_of_le (Ideal.isPrime_of_prime (D.prime i hi)).ne_top hs).symm
  · rintro rfl
    exact Ideal.subset_span (Set.mem_singleton _)

theorem ProductData.nonzero {i : 𝓞 K} (hi : i ∈ D.S ∪ D.L) : i ≠ 0 :=
  fun h => (D.prime i hi).ne_zero (Ideal.span_singleton_eq_bot.mpr h)

theorem ProductData.raw_ne {u : ProductIndex K} (hu : u ∈ D.pairs) : D.raw u ≠ 0 := by
  obtain ⟨h,_,hr⟩ := D.pair hu
  exact mul_ne_zero D.nz (mul_ne_zero (prod_ne_zero_iff.mpr fun i hi =>
    D.nonzero (mem_union_left _ (h hi))) (D.nonzero (mem_union_right _ hr)))

theorem ProductData.mem_value (η : ProductIndex K → (𝓞 K)ˣ) {u : ProductIndex K}
    (hu : u ∈ D.pairs) {i : 𝓞 K} (hi : i ∈ D.S ∪ D.L) :
    D.value η u ∈ Ideal.span {i} ↔ i ∈ u.1 ∨ i = u.2 := by
  let I := Ideal.span ({i} : Set (𝓞 K))
  have hI : I.IsPrime := Ideal.isPrime_of_prime (D.prime _ hi)
  obtain ⟨hs,_,hl⟩ := D.pair hu
  constructor
  · intro h
    have hr := (hI.mem_or_mem h).resolve_left (I.notMem_of_isUnit (η u).isUnit)
    have hm := (hI.mem_or_mem hr).resolve_left (D.avoids _ hi)
    rcases hI.mem_or_mem hm with hF|hL
    · obtain ⟨j,hj,hj'⟩ := Ideal.IsPrime.prod_mem_iff.mp hF
      exact Or.inl (((D.distinct hi (mem_union_left _ (hs hj))).mp hj').symm ▸ hj)
    · exact Or.inr ((D.distinct hi (mem_union_right _ hl)).mp hL)
  · intro h
    apply I.mul_mem_left
    apply I.mul_mem_left
    rcases h with h|h
    · exact I.mul_mem_right _ (Ideal.IsPrime.prod_mem_iff.mpr
        ⟨i,h,Ideal.subset_span (Set.mem_singleton _)⟩)
    · exact I.mul_mem_left _ ((D.distinct hi (mem_union_right _ hl)).mpr h)

theorem ProductData.small (η : ProductIndex K → (𝓞 K)ˣ) {u : ProductIndex K}
    (hu : u ∈ D.pairs) :
    (D.S.filter fun i => D.value η u ∈ Ideal.span {i}) = u.1 := by
  obtain ⟨hs,_,hl⟩ := D.pair hu
  ext i
  rw [mem_filter]
  refine ⟨fun h => ?_,fun h => ⟨hs h,(D.mem_value η hu (mem_union_left _ (hs h))).mpr (.inl h)⟩⟩
  exact ((D.mem_value η hu (mem_union_left _ h.1)).mp h.2).resolve_right
    (fun he => disjoint_left.mp D.disjoint h.1 (he.symm ▸ hl))

theorem ProductData.large (η : ProductIndex K → (𝓞 K)ˣ) {u : ProductIndex K}
    (hu : u ∈ D.pairs) :
    (D.L.filter fun i => D.value η u ∈ Ideal.span {i}) = {u.2} := by
  obtain ⟨hs,_,hl⟩ := D.pair hu
  ext i
  rw [mem_filter,mem_singleton]
  refine ⟨fun h => ?_,?_⟩
  · exact ((D.mem_value η hu (mem_union_right _ h.1)).mp h.2).resolve_left
      (fun hm => disjoint_left.mp D.disjoint (hs hm) h.1)
  · rintro rfl
    exact ⟨hl,(D.mem_value η hu (mem_union_right _ hl)).mpr (.inr rfl)⟩

end SarnakK.Seed
