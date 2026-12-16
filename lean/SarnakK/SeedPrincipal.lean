module

public import SarnakK.SeedHaar
public import SarnakK.SeedPush

/-!
# Translated principal divisors in a resolving quotient

The stronger divisor weights give the sampling probabilities. The
weaker divisors can be used to count admissible queries as soon as they
divide both the original multiplier and the integral shift.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {T : Ideal (𝓞 K)}

omit [NumberField K] in
theorem quotient_dvd {d : 𝓞 K} (ht : T ≤ Ideal.span {d}) (z : 𝓞 K ⧸ T) :
    Ideal.Quotient.mk T d ∣ z ↔ Ideal.Quotient.factor ht z = 0 := by
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  rw [Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul] at hy
    exact (dvd_sub_left (dvd_mul_right d b)).mp
      (Ideal.mem_span_singleton.mp (ht (Ideal.Quotient.eq.mp hy)))
  · exact fun h => map_dvd (Ideal.Quotient.mk T) h

theorem principal_mass [Fintype (𝓞 K ⧸ T)] {d : 𝓞 K} (ht : T ≤ Ideal.span {d}) :
    (𝔼 z : 𝓞 K ⧸ T, if Ideal.Quotient.mk T d ∣ z then
      (Ideal.absNorm (Ideal.span {d}) : ℝ) else 0) = 1 := by
  simpa only [idealMark,quotient_dvd ht] using idealMark_mean ht

variable {α β : Type}

theorem principal_domination [Fintype (𝓞 K ⧸ T)]
    (B : Finset β) (d u b : β → 𝓞 K)
    (ht : ∀ i ∈ B, T ≤ Ideal.span {d i}) (hd : ∀ i ∈ B, d i ≠ 0)
    (ha : ∀ i ∈ B, b i ∣ d i) (hu : ∀ i ∈ B, b i ∣ u i)
    {μ : ℝ} (hμ : 0 < μ) :
    DominatedImage B (fun i => μ⁻¹ * (Ideal.absNorm (Ideal.span {d i}) : ℝ)⁻¹)
      (fun i x => Ideal.Quotient.mk T (d i)*x + Ideal.Quotient.mk T (u i))
      (fun z => ∑ i ∈ B, if Ideal.Quotient.mk T (b i) ∣ z then 1 else 0) μ := by
  refine dominated_multipliers B _ _ _ _ ?_ (fun i hi => principal_mass (ht i hi))
    (fun i hi => map_dvd _ (ha i hi)) (fun i hi => map_dvd _ (hu i hi)) hμ
  intro i hi
  apply Nat.cast_pos.mpr
  apply Nat.pos_of_ne_zero
  intro h
  exact hd i hi (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp h))

omit [NumberField K] in
theorem forced_union (S : Finset α) (p : α → Ideal (𝓞 K)) (ht : ∀ i, T ≤ p i)
    {F : Finset α} (hF : F ⊆ S) (a b u v : 𝓞 K)
    (hf : ∀ i ∈ F, b ∈ p i) (hu : ∀ i ∈ S, a*v - u ∈ p i)
    (x : 𝓞 K ⧸ T) :
    F ∪ primeHits S p ht (x + Ideal.Quotient.mk T v) ⊆
      primeHits S p ht (Ideal.Quotient.mk T (b*a)*x + Ideal.Quotient.mk T (b*u)) := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [← map_add,← map_mul,← map_add,primeHits_mk,primeHits_mk,mul_assoc,← mul_add]
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact mem_filter.mpr ⟨hF hi,(p i).mul_mem_right _ (hf i hi)⟩
  · obtain ⟨hs,hz⟩ := mem_filter.mp hi
    have hm := (p i).sub_mem ((p i).mul_mem_left a hz) (hu i hs)
    rw [show a*(z+v) - (a*v-u) = a*z+u by ring] at hm
    exact mem_filter.mpr ⟨hs,(p i).mul_mem_left b hm⟩

end SarnakK.Seed
