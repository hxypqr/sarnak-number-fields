module

public import SarnakK.RaisingBridgeBlock
public import SarnakK.IdealRows
public import SarnakK.IdealPair

/-!
# The one-row and two-row bounds for ideal residues

The simultaneous congruences form a coset of the product ideal.
After normalization the packing bound costs the norm divided by
block volume plus a constant depending only on the coordinates.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Filter
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {V D : Type} [Fintype V]

theorem ideal_block_counts (v : V → 𝓞 K) (I : D → Ideal (𝓞 K)) [∀ d, Fintype (𝓞 K ⧸ I d)]
    (hn : ∀ d, I d ≠ ⊥) (hp : Pairwise (fun d j => IsCoprime (I d) (I j)))
    {c A C : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h₁ : ∀ d, (Ideal.absNorm (I d) : ℝ) ≤ C * Fintype.card V)
    (h₂ : ∀ d j, d ≠ j → (Ideal.absNorm (I d) : ℝ) * Ideal.absNorm (I j) ≤ A * Fintype.card V)
    (hpack : ∀ T : Ideal (𝓞 K), T ≠ ⊥ → ∀ S : Finset V,
      (∀ x ∈ S, ∀ y ∈ S, v x - v y ∈ T) →
      (S.card : ℝ) ≤ 1 + c * Fintype.card V / (Ideal.absNorm T : ℝ)) :
    BlockCounts (fun d x => Ideal.Quotient.mk (I d) (v x)) (A + c) (C + c) := by
  have aux (T : Ideal (𝓞 K)) (ht : T ≠ ⊥) (S : Finset V) {B : ℝ}
      (hb : (Ideal.absNorm T : ℝ) ≤ B * Fintype.card V)
      (h : ∀ x ∈ S, ∀ y ∈ S, v x - v y ∈ T) :
      (Ideal.absNorm T : ℝ) * S.card ≤ (B+c) * Fintype.card V := by
    have hpos : 0 < (Ideal.absNorm T : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ht)
    refine le_trans (mul_le_mul_of_nonneg_left (hpack T ht S h) hpos.le) ?_
    rw [mul_add,mul_one,mul_div_cancel₀ _ hpos.ne',add_mul]
    exact add_le_add hb le_rfl
  refine ⟨add_nonneg hA hc,add_nonneg hC hc,?_,?_⟩
  · intro d r
    rw [ideal_quotient_card]
    refine aux (I d) (hn d) _ (h₁ d) ?_
    intro x hx y hy
    exact Ideal.Quotient.eq.mp ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
  intro d j hd r s
  have hne : I d * I j ≠ ⊥ := by
    apply Ideal.absNorm_eq_zero_iff.not.mp
    rw [map_mul]
    exact mul_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (hn d))
      (Ideal.absNorm_eq_zero_iff.not.mpr (hn j))
  have hm : (Ideal.absNorm (I d * I j) : ℝ) =
      (Ideal.absNorm (I d) : ℝ) * Ideal.absNorm (I j) := by rw [map_mul,Nat.cast_mul]
  rw [ideal_quotient_card,ideal_quotient_card,← hm]
  refine aux _ hne _ (hm.trans_le (h₂ d j hd)) ?_
  intro x hx y hy
  rw [Ideal.mul_eq_inf_of_isCoprime (hp hd)]
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨a',b'⟩ := (Finset.mem_filter.mp hy).2
  exact ⟨Ideal.Quotient.eq.mp (a.trans a'.symm), Ideal.Quotient.eq.mp (b.trans b'.symm)⟩

theorem eventual_ideal_block_counts (e : Coordinates K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∀ {V D : Type} [Fintype V] (v : V → 𝓞 K),
    Function.Injective v → (∀ x y j, |(e (v x - v y) j : ℝ)| ≤ t) →
    t ^ Module.finrank ℚ K ≤ Fintype.card V →
    ∀ (I : D → Ideal (𝓞 K)) [∀ d, Fintype (𝓞 K ⧸ I d)],
    (∀ d, I d ≠ ⊥) → Pairwise (fun d j => IsCoprime (I d) (I j)) →
    ∀ {A C : ℝ}, 0 ≤ A → 0 ≤ C →
    (∀ d, (Ideal.absNorm (I d) : ℝ) ≤ C * Fintype.card V) →
    (∀ d j, d ≠ j → (Ideal.absNorm (I d) : ℝ) * Ideal.absNorm (I j) ≤ A * Fintype.card V) →
    BlockCounts (fun d x => Ideal.Quotient.mk (I d) (v x)) (A + c) (C + c) := by
  obtain ⟨c,hc,hpack⟩ := coset_packing e
  refine ⟨c,hc,?_⟩
  filter_upwards [hpack] with t ht
  intro V D _ v hv hdiam hcard I _ hn hp A C hA hC h₁ h₂
  refine ideal_block_counts v I hn hp hc.le hA hC h₁ h₂ ?_
  intro T hT S h
  exact (ht v hv hdiam T hT S h).trans (add_le_add le_rfl
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcard hc.le) (by positivity)))

end SarnakK.PrimeTransfer
