module

public import SarnakK.RowBridgeModels
public import SarnakK.RowBridgeMixed

/-!
# The full top average on a composite row and the omitted average on a prime row
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {B V I J : Type} [Fintype B] [Fintype V] [Fintype I] [DecidableEq I]
    {Z : I → Type} [∀ i, Fintype (Z i)]
    [Nonempty B] [Nonempty V] [∀ i, Nonempty (Z i)] [Fintype J] [Nonempty J]
    (r : ∀ i, V → Z i) (A : J → V → ℝ) (hA : ∀ j v, |A j v| ≤ 1)
    {b t : ℝ} (hb₀ : 0 ≤ b) (ht : 0 < t) (hs : t * (4*b) ≤ 1/2)
variable [Nonempty I]

include hA hb₀ ht hs in
theorem MarkedRow.top_mean {X : Type} [Fintype X] [Nonempty X] (D : MarkedRow B X V)
    (hr : ∀ x i, Function.Injective (fun v : ↥(D.support x) => r i v.val))
    (hb : ∀ a x v i, D.weight a x v / Fintype.card V *
      ((Fintype.card I : ℝ)⁻¹ * Fintype.card (Z i)) ≤ b) :
    ∃ g : B → X → (∀ i, Z i) → ℝ,
      (𝔼 a, 𝔼 x, 𝔼 z, g a x z) ≤ primeBudget (Fintype.card (J × J)) b t 0 1 ∧
      ∀ a x z j k, loss (withMean (D.weight a x) (markVector (residueHit r) z)) (A j) (A k) ≤
        loss (D.weight a x) (A j) (A k) + g a x z := by
  obtain ⟨g,hg,hpair⟩ := (D.external Z A hA).upper_prime r none
    (fun i => by simp [external]) (fun a _ i _ => hr a.2 i)
    hb₀ ht hs (fun a _ => hb a.1 a.2)
  rw [← Finset.univ_product_univ,Finset.expect_product] at hg
  refine ⟨fun a x => g (a,x),hg,fun a x z j k => ?_⟩
  have hh := hpair (a,x) z j k
  simp only [primeDensity_all] at hh
  exact hh

def topRow (W : B → V → ℝ) (hW : ∀ a v, 0 ≤ W a v) (hm : ∀ v, (𝔼 a, W a v) ≤ 1)
    (p : I) : MarkedRow B (∀ i, Z i) V where
  base := W
  mark z v := markVector (residueHit r) z v p
  nonneg := hW
  positive z v := by unfold markVector residueHit; split <;> positivity
  mass := hm
  mean v := mark_mean (residueHit r) (residueHit_mean r) p v

variable (W : B → V → ℝ) (hW : ∀ a v, 0 ≤ W a v) (hm : ∀ v, (𝔼 a, W a v) ≤ 1)

include hA hb₀ ht hs in
theorem top_omitted (p : I)
    (hr : ∀ z i, i ≠ p → Function.Injective
      (fun v : ↥((topRow r W hW hm p).support z) => r i v.val))
    (hb : ∀ a z v i, onRow (W a) (markVector (residueHit r) z) p v / Fintype.card V *
      ((Fintype.card I : ℝ)⁻¹ * Fintype.card (Z i)) ≤ b) :
    ∃ g : B → (∀ i, Z i) → ℝ,
      (𝔼 a, 𝔼 z, g a z) ≤
        primeBudget (Fintype.card (J × J)) b t (Fintype.card I : ℝ)⁻¹ 1 ∧
      ∀ a z j k, let m := markVector (residueHit r) z
                 let w := onRow (W a) m p
                 loss (fun v => w v * others (m v) p) (A j) (A k) ≤
                   loss w (A j) (A k) + g a z := by
  let D := topRow r W hW hm p
  have hf (z u : ∀ i, Z i) : D.mark (freeze {p} z u) = D.mark z := by
    funext v
    simp only [D,topRow,markVector,freeze_agree _ _ _ (Finset.mem_singleton_self p)]
  obtain ⟨g,hg,hpair⟩ := (D.internal {p} hf A hA).upper_prime r (some p)
    (fun i => by simp [MarkedRow.internal,eq_comm])
    (fun _ z i hi => hr z i (fun he => hi (Finset.mem_singleton.mpr he))) hb₀ ht hs hb
  refine ⟨g,hg,fun a z j k => ?_⟩
  have hh := hpair a z j k
  simp only [primeDensity_rest] at hh
  exact hh

end SarnakK.RecordFit
