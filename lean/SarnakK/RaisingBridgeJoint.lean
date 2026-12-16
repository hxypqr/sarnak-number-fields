module

public import SarnakK.RaisingBridgeIdeals
public import SarnakK.RaisingBridgeDensity

/-!
# Joint residue density of distinct starting points

Pairwise coprimality places all blocks with a given tuple of residues
in one coset. Packing that coset suffices for a bounded density if
the largest sampling weight is inversely proportional to the volume
and the product modulus has norm at most the volume.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Filter
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {X D : Type} [Fintype X] [Fintype D]

theorem ideal_product_density (v : X → 𝓞 K) (I : D → Ideal (𝓞 K))
    [∀ d, Fintype (𝓞 K ⧸ I d)] (p : X → ℝ)
    (hn : ∀ d, I d ≠ ⊥) (hp : Pairwise (fun d j => IsCoprime (I d) (I j)))
    {c M B : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (hw : ∀ x, p x ≤ M / B)
    (hs : (∏ d, (Ideal.absNorm (I d) : ℝ)) ≤ B)
    (hpack : ∀ T : Ideal (𝓞 K), T ≠ ⊥ → ∀ S : Finset X,
      (∀ x ∈ S, ∀ y ∈ S, v x - v y ∈ T) →
      (S.card : ℝ) ≤ 1 + c * B / (Ideal.absNorm T : ℝ)) :
    ProductDensity p (fun d x => Ideal.Quotient.mk (I d) (v x))
      (uniformResidue (fun d => 𝓞 K ⧸ I d)) ((1+c) * M) := by
  let T := ∏ d, I d
  have ht : T ≠ ⊥ := by
    apply Ideal.absNorm_eq_zero_iff.not.mp
    unfold T
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun d _ => Ideal.absNorm_eq_zero_iff.not.mpr (hn d)
  have ht' : 0 < (Ideal.absNorm T : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ht)
  have he : (Ideal.absNorm T : ℝ) = ∏ d, (Ideal.absNorm (I d) : ℝ) := by
    unfold T
    rw [map_prod,Nat.cast_prod]
  have hT : T = ⨅ d, I d := by
    simpa [T] using Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := I) (s := Finset.univ)
      (fun _ _ _ _ h => hp h)
  refine ProductDensity.of_counts _ _ _ (M / B) hw fun r => ?_
  let S := Finset.univ.filter (fun x => (fun d => Ideal.Quotient.mk (I d) (v x)) = r)
  have hc : (S.card : ℝ) ≤ 1 + c * B / (Ideal.absNorm T : ℝ) := by
    refine hpack T ht S ?_
    intro x hx y hy
    rw [hT, Ideal.mem_iInf]
    exact fun d => Ideal.Quotient.eq.mp (congrFun
      ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) d)
  have hcount : (S.card : ℝ) * (Ideal.absNorm T : ℝ) ≤ (1+c) * B := by
    refine le_trans (mul_le_mul_of_nonneg_right hc ht'.le) ?_
    rw [add_mul,one_mul,div_mul_cancel₀ _ ht'.ne',add_mul,one_mul]
    exact add_le_add (he.trans_le hs) le_rfl
  simp only [uniformResidue,ideal_quotient_card,Finset.prod_inv_distrib,← he,← div_eq_mul_inv]
  rw [le_div_iff₀ ht']
  change (S.card : ℝ) * (M / B) * _ ≤ _
  calc
    _ = ((S.card : ℝ) * (Ideal.absNorm T : ℝ)) * (M / B) := by ring
    _ ≤ (1+c) * B * (M / B) := mul_le_mul_of_nonneg_right hcount (div_nonneg hM hB.le)
    _ = _ := by rw [mul_assoc,mul_div_cancel₀ _ hB.ne']

theorem eventual_ideal_product_density (e : Coordinates K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ {X D : Type} [Fintype X] [Fintype D]
    (v : X → 𝓞 K), Function.Injective v → (∀ x y j, |(e (v x - v y) j : ℝ)| ≤ t) →
    ∀ (I : D → Ideal (𝓞 K)) [∀ d, Fintype (𝓞 K ⧸ I d)] (p : X → ℝ),
    (∀ d, I d ≠ ⊥) → Pairwise (fun d j => IsCoprime (I d) (I j)) →
    ∀ {M : ℝ}, 0 ≤ M → (∀ x, p x ≤ M / t ^ Module.finrank ℚ K) →
    (∏ d, (Ideal.absNorm (I d) : ℝ)) ≤ t ^ Module.finrank ℚ K →
    ProductDensity p (fun d x => Ideal.Quotient.mk (I d) (v x))
      (uniformResidue (fun d => 𝓞 K ⧸ I d)) ((1+c) * M) := by
  obtain ⟨c,hc,hpack⟩ := coset_packing e
  refine ⟨c,hc,?_⟩
  filter_upwards [hpack,eventually_gt_atTop (0 : ℝ)] with t ht hpos
  intro X D _ _ v hv hdiam I _ p hn hp M hM hw hs
  exact ideal_product_density v I p hn hp hM (by positivity) hw hs (ht v hv hdiam)

end SarnakK.PrimeTransfer
