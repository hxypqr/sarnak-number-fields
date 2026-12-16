module

public import SarnakK.SeedTail
public import SarnakK.IdealMoment

/-!
# Small-prime hit law on an arbitrary resolving quotient

Only pairwise ideal coprimality is needed. In particular different
prime ideals above a single rational prime may both participate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open NumberField Finset
open scoped Classical BigOperators

variable {K α : Type} [Field K] [NumberField K]
    {T : Ideal (𝓞 K)} (S : Finset α) (p : α → Ideal (𝓞 K))
    (ht : ∀ i, T ≤ p i)

def primeHits (z : 𝓞 K ⧸ T) : Finset α :=
  S.filter fun i => Ideal.Quotient.factor (ht i) z = 0

omit [NumberField K] in
theorem primeHits_mk (x : 𝓞 K) :
    primeHits S p ht (Ideal.Quotient.mk T x) = S.filter fun i => x ∈ p i := by
  ext i
  simp only [primeHits,mem_filter,Ideal.Quotient.factor_mk,Ideal.Quotient.eq_zero_iff_mem]

set_option maxHeartbeats 800000 in
theorem ideal_hit_law [Fintype (𝓞 K ⧸ T)] (hT : T ≠ ⊥)
    (hc : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (p i) (p j)) :
    HitLaw S (fun i => (Ideal.absNorm (p i) : ℝ)⁻¹) (primeHits S p ht) := by
  refine ⟨fun _ => filter_subset _ _,?_⟩
  intro A hA
  let q := ∏ i ∈ A, p i
  have he : q = ⨅ i ∈ A, p i :=
    Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun i hi j hj h => hc i (hA hi) j (hA hj) h)
  have hq : T ≤ q := by rw [he]; exact le_iInf fun i => le_iInf fun _ => ht i
  have hn : q ≠ ⊥ := fun h => hT (bot_unique (h ▸ hq))
  have hp : (Ideal.absNorm q : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hn)
  have hfactor (z : 𝓞 K ⧸ T) :
      (if A ⊆ primeHits S p ht z then (1:ℝ) else 0) =
        idealMark hq z * (Ideal.absNorm q : ℝ)⁻¹ := by
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    have hi : A ⊆ primeHits S p ht (Ideal.Quotient.mk T x) ↔ x ∈ q := by
      rw [primeHits_mk,he]
      simp only [Ideal.mem_iInf]
      exact ⟨fun h i hi => (mem_filter.mp (h hi)).2,
        fun h i hi => mem_filter.mpr ⟨hA hi,h i hi⟩⟩
    by_cases hx : x ∈ q <;> simp [hi,idealMark_mk,hx,hp]
  simp_rw [hfactor]
  rw [← expect_mul,idealMark_mean,one_mul]
  simp [q,map_prod,prod_inv_distrib]

end SarnakK.Seed
