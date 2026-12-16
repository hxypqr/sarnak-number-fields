module

public import SarnakK.RowBridgePrice

/-!
# Diameter and norm tests for all four comparisons
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open NumberField CellLaw OrdinaryLaw

variable {K S V T : Type} [Field K] [NumberField K]
    [Fintype S] [DecidableEq S] {I : S → Type} [∀ s, Fintype (I s)]
    [∀ s, DecidableEq (I s)] [Fintype T] [Fintype V]
    {p : (Σ s, I s) → Ideal (𝓞 K)} {P : T → Ideal (𝓞 K)}
    {v : V → 𝓞 K} {N X Z : ℝ}

omit [DecidableEq S] [Fintype T] [Fintype V] in
theorem separation_of_norms (hX : 0 ≤ X) (hN : X ≤ N)
    (hp : ∀ i, X ≤ (Ideal.absNorm (p i) : ℝ))
    (hP : ∀ i, N ≤ (Ideal.absNorm (P i) : ℝ))
    (hr : ∀ d, N ≤ (Ideal.absNorm (rowModulus p d) : ℝ))
    (hd : ∀ x y, (Ideal.absNorm (Ideal.span {v x - v y}) : ℝ) < N * X) :
    RowSeparation p P v := by
  have h {a b : ℕ} (ha : N ≤ (a : ℝ)) (hb : X ≤ (b : ℝ)) (x y : V) :
      Ideal.absNorm (Ideal.span {v x - v y}) < a * b := by
    exact_mod_cast (hd x y).trans_le (mul_le_mul ha hb hX (by positivity))
  exact ⟨fun d i _ => h (hr d) (hp i),fun d i => h (hr d) (hN.trans (hP i)),
    fun i j => h (hP i) (hp j),fun i j _ => h (hP i) (hN.trans (hP j))⟩

variable [∀ i, Fintype (𝓞 K ⧸ p i)] [∀ l, Nontrivial (𝓞 K ⧸ p l)]
    [∀ s, Nontrivial (I s)] {M L ε C c : ℝ} {H H' : ℕ}

set_option maxHeartbeats 800000 in
/-- Use the same upper norm Z for the composite rows and the top band.
The entropy input c only concerns the lower dictionary. -/
theorem price_of_norms
    (hc : PrefixIdealBound K C) (hC : 1 ≤ C)
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hH : 0 < H) (hH' : H ≤ H') (hn : ∀ i, H'^3 < Ideal.absNorm (p i))
    (hT : (Fintype.card T : ℝ)⁻¹ ≤ ε)
    (hε : 0 < ε) (h₈ : ε ≤ 1/8) (hM : 0 ≤ M) (hL : 0 < L) (hZ : 0 ≤ Z)
    (hr : ∀ d, (Ideal.absNorm (rowModulus p d) : ℝ) ≤ Z)
    (hP : ∀ i, (Ideal.absNorm (P i) : ℝ) ≤ Z)
    (A : S → ℝ) (hA : ∀ s i, (Ideal.absNorm (p ⟨s,i⟩) : ℝ) ≤ A s)
    (hrest : restBound (fun l => 𝓞 K ⧸ p l) A ≤ L)
    (hclip : (∏ s, (1 + A s / Fintype.card (I s))) ≤ ε * L)
    (hband : (Fintype.card T : ℝ)⁻¹ * Z ≤ L)
    (D : Type) [Fintype D] [Nonempty D] (hD : Real.log (2 * (Fintype.card D : ℝ)) ≤ c)
    (n : ℕ) (hs : M*Z/n*L*(2*c) ≤ ε^2) :
    ∃ a : RowScale p P M n, a.price (Fintype.card (D × D)) H ≤ 36000 * C * ε := by
  have h : RowCaps p P M n (M*Z/n) L ε :=
    ⟨A,hA,by positivity,hL,hclip,hrest,
      fun i => (mul_le_mul_of_nonneg_left (hP i) (by positivity)).trans hband,
      fun d => by gcongr; exact hr d,
      fun i => by gcongr; exact hP i⟩
  obtain ⟨h₁,h₂⟩ := pair_budget D hD
  exact h.affordable hC hc hp hH (fun i => (Nat.pow_le_pow_left hH' 3).trans_lt (hn i))
    hT hε h₈ hM h₁ hs h₂

end SarnakK.RecordFit
