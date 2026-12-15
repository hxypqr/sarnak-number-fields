module

public import SarnakK.IdealPair

/-!
# Overlap for rows sharing some prime ideals

At a dictionary stage each row contains one prime from every slot.
Two different tuples can share most of their prime ideals. An extra
prime of the second row, together with the whole first row, suffices
to control the difference of two simultaneous hits.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {V : Type} [Fintype V]

theorem ideal_extra_prime_overlap (v : V → 𝓞 K) (hv : Function.Injective v)
    {p q r : Ideal (𝓞 K)} (hqr : q ≤ r) (hcop : IsCoprime p r)
    (hdiam : ∀ x y, Ideal.absNorm (Ideal.span {v x - v y}) < Ideal.absNorm p * Ideal.absNorm r)
    (a : 𝓞 K ⧸ p) (b : 𝓞 K ⧸ q) :
    (Finset.univ.filter (fun x =>
      a = Ideal.Quotient.mk p (v x) ∧ b = Ideal.Quotient.mk q (v x))).card ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_)
    (ideal_pair_overlap v hv hcop hdiam a (Ideal.Quotient.factor hqr b))
  intro x hx
  obtain ⟨hx, hpx, hqx⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨hx, hpx, ?_⟩
  rw [hqx, Ideal.Quotient.factor_mk]

/-- Different squarefree products of equal length have an extra prime.
The norm condition is required only for primes absent from the first row. -/
theorem product_rows_overlap {I : Type}
    (v : V → 𝓞 K) (hv : Function.Injective v)
    (P : I → Ideal (𝓞 K)) (hinj : Function.Injective P)
    (hp : ∀ i, (P i).IsPrime) (h0 : ∀ i, P i ≠ ⊥)
    (s t : Finset I) (hc : s.card = t.card) (hne : s ≠ t)
    (hdiam : ∀ i ∈ t, i ∉ s → ∀ x y,
      Ideal.absNorm (Ideal.span {v x - v y}) <
        Ideal.absNorm (∏ j ∈ s, P j) * Ideal.absNorm (P i))
    (a : 𝓞 K ⧸ (∏ i ∈ s, P i)) (b : 𝓞 K ⧸ (∏ i ∈ t, P i)) :
    (Finset.univ.filter (fun x =>
      a = Ideal.Quotient.mk (∏ i ∈ s, P i) (v x) ∧
      b = Ideal.Quotient.mk (∏ i ∈ t, P i) (v x))).card ≤ 1 := by
  obtain ⟨r, hrt, hrs⟩ : ∃ r ∈ t, r ∉ s := by
    by_contra! h
    exact hne (Finset.eq_of_subset_of_card_le (show t ⊆ s from fun i hi => h i hi) hc.le).symm
  have hqr : (∏ j ∈ t, P j) ≤ P r := Ideal.prod_le_inf.trans (Finset.inf_le hrt)
  have hcop : IsCoprime (∏ j ∈ s, P j) (P r) := by
    refine IsCoprime.prod_left fun j hj => ?_
    exact prime_ideal_coprime (hp j) (h0 j) (hp r) (h0 r)
      (fun h => hrs (hinj h ▸ hj))
  exact ideal_extra_prime_overlap v hv hqr hcop (hdiam r hrt hrs) a b

end SarnakK
