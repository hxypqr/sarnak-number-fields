module

public import SarnakK.LawEntropyGeometry
public import SarnakK.IdealPair

/-!
# The one-intersection bound over the ring of integers

The additional ideal supplied by a differing slot enlarges the norm of
the first row's modulus. A lower bound for each slot and a coordinate
diameter bound therefore suffice uniformly over the public data.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped NumberField Classical

variable {K B V S : Type} [Field K] [NumberField K] [Fintype S]
    {I : S → Type} (p : (Σ s, I s) → Ideal (𝓞 K))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (r : B → ∀ s i, 𝓞 K ⧸ p ⟨s,i⟩) (v : V → 𝓞 K)

include hp in
theorem rowHits_by_norm (a : ∀ s i, 𝓞 K ⧸ p ⟨s,i⟩)
    (hv : Function.Injective v)
    (hd : ∀ (d : ∀ s, I s) (t : S) (i : I t), d t ≠ i → ∀ x y,
      Ideal.absNorm (Ideal.span {v x - v y}) <
        (∏ s, Ideal.absNorm (p ⟨s,d s⟩)) * Ideal.absNorm (p ⟨t,i⟩))
    (b : B) (d j : ∀ s, I s) (hne : d ≠ j) :
    Set.Subsingleton {x | rowHits a (stageResidues p r v) b x d ∧
      rowHits a (stageResidues p r v) b x j} := by
  refine rowHits_separated p hp r v a ?_ b d j hne
  intro k t i hki hc x y hx hy
  refine hv (ideal_pair_separation hc hx hy ?_)
  rw [rowModulus_product p hp k,map_prod]
  exact hd k t i hki x y

include hp in
theorem rowHits_by_scale (a : ∀ s i, 𝓞 K ⧸ p ⟨s,i⟩)
    (hv : Function.Injective v) (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ) (A : S → ℝ), 0 ≤ R → (∀ s, 0 ≤ A s) →
      (∀ x y k, |(e (v x - v y) k : ℝ)| ≤ R) →
      (∀ s i, A s ≤ (Ideal.absNorm (p ⟨s,i⟩) : ℝ)) →
      (∀ t, C * R ^ Module.finrank ℚ K < (∏ s, A s) * A t) →
      ∀ b d j, d ≠ j → Set.Subsingleton {x | rowHits a (stageResidues p r v) b x d ∧
        rowHits a (stageResidues p r v) b x j} := by
  obtain ⟨C,hC,h⟩ := coordinate_norm_cap e
  refine ⟨C,hC,?_⟩
  intro R A hR hA hdiam hmin hgap
  refine rowHits_by_norm p hp r v a hv ?_
  intro d t i _ x y
  have hprod := Finset.prod_le_prod₀ (s := Finset.univ) (fun s _ => hA s)
    (fun s _ => hmin s (d s))
  have hbound := (h R hR _ (hdiam x y)).trans_lt ((hgap t).trans_le
    (mul_le_mul hprod (hmin t i) (hA t) (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)))
  exact_mod_cast hbound

end SarnakK.CellLaw
