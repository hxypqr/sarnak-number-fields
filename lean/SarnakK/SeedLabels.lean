module

public import SarnakK.SeedQueries
public import SarnakK.SeedUpper

/-!
# Counting the labels of an initial divisor

Each element of the family carries a subset of m small prime ideals
and a single large prime ideal. The labels are recorded as ideals and
are not required to lie above distinct rational primes.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K α β γ : Type} [Field K] [NumberField K] {T : Ideal (𝓞 K)}
    {S : Finset α} {p : α → Ideal (𝓞 K)} {B : Finset β} {d : β → 𝓞 K}

omit [NumberField K] in
theorem primeHits_mul (ht : ∀ i, T ≤ p i)
    (hp : ∀ i ∈ S, (p i).IsPrime) (a : 𝓞 K) (z : 𝓞 K ⧸ T) :
    primeHits S p ht (Ideal.Quotient.mk T a * z) =
      S.filter (fun i => a ∈ p i) ∪ primeHits S p ht z := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [← map_mul,primeHits_mk,primeHits_mk]
  ext i
  simp only [mem_filter,mem_union]
  constructor
  · rintro ⟨hi,hm⟩
    exact ((hp i hi).mem_or_mem hm).imp (fun ha => ⟨hi,ha⟩) (fun hx => ⟨hi,hx⟩)
  · rintro (⟨hi,ha⟩ | ⟨hi,hx⟩)
    · exact ⟨hi,(p i).mul_mem_right _ ha⟩
    · exact ⟨hi,(p i).mul_mem_left _ hx⟩

omit [NumberField K] in
theorem hits_of_factor (ht : ∀ i, T ≤ p i) {a : 𝓞 K} {z : 𝓞 K ⧸ T}
    (hz : Ideal.Quotient.mk T a ∣ z) :
    S.filter (fun i => a ∈ p i) ⊆ primeHits S p ht z := by
  obtain ⟨y,rfl⟩ := hz
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← map_mul,primeHits_mk]
  intro i hi
  obtain ⟨hs,ha⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨hs,(p i).mul_mem_right _ ha⟩

def weakCard (T : Ideal (𝓞 K)) (B : Finset β) (d : β → 𝓞 K) (z : 𝓞 K ⧸ T) : ℕ :=
  (B.filter fun k => Ideal.Quotient.mk T (d k) ∣ z).card

omit [NumberField K] in
theorem weakCount_eq_card (z : 𝓞 K ⧸ T) :
    weakCount T B d z = (weakCard T B d z : ℝ) := by
  simp only [weakCard,weakCount,← sum_filter,sum_const,nsmul_eq_mul,mul_one]

structure LabelData (S : Finset α) (p : α → Ideal (𝓞 K)) (L : Finset γ)
    (q : γ → Ideal (𝓞 K)) (B : Finset β) (d : β → 𝓞 K) (m : ℕ) where
  large : β → γ
  small_size : ∀ k ∈ B, (S.filter fun i => d k ∈ p i).card = m
  large_eq : ∀ k ∈ B, (L.filter fun i => d k ∈ q i) = {large k}
  unique : Set.InjOn (fun k => (S.filter (fun i => d k ∈ p i),large k)) ↑B

variable {L : Finset γ} {q : γ → Ideal (𝓞 K)} {m : ℕ}

omit [NumberField K] in
theorem LabelData.fibre (D : LabelData S p L q B d m)
    (ht : ∀ i, T ≤ p i) (hs : ∀ i, T ≤ q i) (z : 𝓞 K ⧸ T) :
    weakCard T B d z ≤
      (primeHits S p ht z).card.choose m * (primeHits L q hs z).card := by
  unfold weakCard
  refine divisor_card _ (fun k => S.filter fun i => d k ∈ p i) D.large
    (D.unique.mono (filter_subset _ B)) (fun k hk => D.small_size k (mem_filter.mp hk).1)
    _ _ (fun k hk => hits_of_factor ht (mem_filter.mp hk).2) ?_
  intro k hk
  obtain ⟨hb,hd⟩ := mem_filter.mp hk
  have h := hits_of_factor (S := L) hs hd
  rw [D.large_eq k hb] at h
  exact singleton_subset_iff.mp h

end SarnakK.Seed
