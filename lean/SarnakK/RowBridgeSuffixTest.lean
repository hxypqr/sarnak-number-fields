module

public import SarnakK.RowBridgeModels
public import SarnakK.RowBridgeSlotBudget
public import SarnakK.RowBridgeMixed

/-!
# Conditional comparisons at the selected and unselected suffix coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open SarnakK.CellLaw

variable {S : Type} [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    {Z : (Σ s, I s) → Type} [∀ l, Fintype (Z l)]
    [∀ l, Nontrivial (Z l)] [∀ s, Nontrivial (I s)]
    {B V J : Type} [Fintype B] [Fintype V] [Fintype J] [Nonempty B] [Nonempty V] [Nonempty J]
    (r : ∀ l, V → Z l) (C : J → V → ℝ) (hC : ∀ j v, |C j v| ≤ 1)
    (A : S → ℝ) (hA : ∀ s i, (Fintype.card (Z ⟨s,i⟩) : ℝ) ≤ A s)
    {H : ℕ} {b t : ℝ} (hb₀ : 0 ≤ b) (ht : 0 < t) (hs : t * (4*b) ≤ 1/2)

def compositeVector (z : ∀ l, Z l) (v : V) (d : ∀ s, I s) : ℝ :=
  selectedMark (fun l => r l v) d z

def compositeTest (W : V → ℝ) (z : ∀ l, Z l) (d : ∀ s, I s) (v : V) : ℝ :=
  onRow W (compositeVector r z) d v * restMark (fun l => r l v) d z

def suffixRow (W : B → V → ℝ) (hW : ∀ a v, 0 ≤ W a v) (hm : ∀ v, (𝔼 a, W a v) ≤ 1)
    (d : ∀ s, I s) : MarkedRow B (∀ l, Z l) V where
  base := W
  mark z v := compositeVector r z v d
  nonneg := hW
  positive z v := selectedMark_nonneg (fun l => r l v) d z
  mass := hm
  mean v := selectedMark_mean (fun l => r l v) d

def suffixPenalty (Z : (Σ s, I s) → Type) [∀ l, Fintype (Z l)]
    (d : ∀ s, I s) (n H : ℕ) (b t : ℝ) : ℝ :=
  flagBudget (fun i : {i // i ∉ rowKeep d} => Z i.val) n H b t 1

def clipPenalty (Z : (Σ s, I s) → Type) [∀ l, Fintype (Z l)]
    (n H : ℕ) (b t θ : ℝ) : ℝ :=
  flagBudget (fun i : {i // i ∉ (∅ : Finset (Σ s, I s))} => Z i.val) n H b t 1 + 4*θ

include hC hA hb₀ ht hs in
set_option maxHeartbeats 1000000 in
theorem MarkedRow.suffix_average {X : Type} [Fintype X] [Nonempty X] (D : MarkedRow B X V)
    (hr : ∀ x l, Function.Injective (fun v : ↥(D.support x) => r l v.val))
    (hH : ∀ x, (D.support x).card ≤ H)
    {L θ : ℝ} (hL : 0 < L) (hθ : 0 ≤ θ)
    (h₂ : (∏ s, (1 + A s / Fintype.card (I s))) ≤ θ * L)
    (hb : ∀ a x v, D.weight a x v / Fintype.card V * L ≤ b) :
    ∃ g : B → (∀ l, Z l) → X → ℝ,
      (𝔼 a, 𝔼 z, 𝔼 x, g a z x) ≤ clipPenalty Z (Fintype.card (J × J)) H b t θ ∧
      ∀ a z x j k, loss (D.weight a x) (C j) (C k) ≤
        loss (withMean (D.weight a x) (compositeVector r z)) (C j) (C k) + g a z x := by
  let U (v : V) := allMark (fun l => r l v)
  obtain ⟨g,hg,hpair⟩ := (D.external Z C hC).lower_clipped r U
    (fun v z u h => allMark_congr _ z u (fun l => h l (Finset.notMem_empty _)))
    (fun a _ i _ => hr a.2 i) (fun a _ => hH a.2)
    (fun v z => allMark_nonneg _ z) (fun v => allMark_mean _)
    hb₀ ht hs hL hθ (fun v => (allMark_second (fun l => r l v) A hA).trans h₂)
    (fun a _ => hb a.1 a.2)
  rw [← Finset.univ_product_univ,Finset.expect_product] at hg
  refine ⟨fun a z x => g (a,x) z,le_trans ?_ hg,fun a z x j k => hpair (a,x) z j k⟩
  exact Finset.expect_le_expect fun a _ => by rw [Finset.expect_comm]

variable (W : B → V → ℝ) (hW : ∀ a v, 0 ≤ W a v) (hm : ∀ v, (𝔼 a, W a v) ≤ 1)

include hC hA hb₀ ht hs in
set_option maxHeartbeats 1000000 in
theorem suffix_comparison (d : ∀ s, I s)
    (hr : ∀ z l, l ∉ rowKeep d → Function.Injective
      (fun v : ↥((suffixRow r W hW hm d).support z) => r l v.val))
    (hH : ∀ z, ((suffixRow r W hW hm d).support z).card ≤ H)
    (hb : ∀ a z v, onRow (W a) (compositeVector r z) d v / Fintype.card V *
      restBound Z A ≤ b) :
    ∃ g : B → (∀ l, Z l) → ℝ,
      (𝔼 a, 𝔼 z, g a z) ≤ suffixPenalty Z d (Fintype.card (J × J)) H b t ∧
      ∀ a z j k, loss (onRow (W a) (compositeVector r z) d) (C j) (C k) ≤
        loss (compositeTest r (W a) z d) (C j) (C k) + g a z := by
  let D := suffixRow r W hW hm d
  have hf (z u : ∀ l, Z l) : D.mark (freeze (rowKeep d) z u) = D.mark z := by
    funext v
    exact selectedMark_freeze (fun l => r l v) d z u
  let U (v : V) := restMark (fun l => r l v) d
  exact (D.internal (rowKeep d) hf C hC).lower_bounded r U
    (fun v => restMark_congr (fun l => r l v) d)
    (fun _ => hr) (fun _ => hH) (fun v => restMark_nonneg _ d)
    (fun v => restMark_mean _ d) hb₀ ht hs
    (fun v => restMark_bound (fun l => r l v) d A hA) hb

end SarnakK.RecordFit
