module

public import SarnakK.RowBridgeSupport

/-!
# Comparison of every pair in a lower dictionary
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V I J : Type} [Fintype V]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] {b t : ℝ}

variable (S : Finset V) (r : ∀ i, V → Z i) (w : V → ℝ)
    (U : V → (∀ i, Z i) → ℝ) (B : J → V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hS : ∀ v ∉ S, w v = 0) (hB : ∀ j v, |B j v| ≤ 1)
    (hr : ∀ i, Function.Injective (fun x : ↥S => r i x.val))
    (hU : ∀ v ∈ S, ∀ z, 0 ≤ U v z) (hb₀ : 0 ≤ b)
    (hm : ∀ v ∈ S, (𝔼 z, U v z) = 1)
    (hdep : ∀ v ∈ S, ∀ z y, (∀ i, z i = r i v ↔ y i = r i v) → U v z = U v y)
    (ht : 0 < t) (hs : t * (4*b) ≤ 1/2)

include hw hS hB hr hU hb₀ hm hdep ht hs in
theorem bounded_comparison
    (hb : ∀ v : ↥S, ∀ z, rowWeight S w v * U v.val z ≤ b) :
    ∃ H : (∀ i, Z i) → ℝ,
      (𝔼 z, H z) ≤ flagBudget Z (Fintype.card (J × J)) S.card b t (𝔼 v, w v) ∧
      ∀ z j k, |loss (fun v => w v * U v z) (B j) (B k) - loss w (B j) (B k)| ≤ H z := by
  let F (z : ∀ i, Z i) (q : J × J) :=
    |rowChange (rowWeight S w) (fun v => U v.val z) (rowTest S B q)|
  have hg (pick : (∀ i, Z i) → J × J) :
      (𝔼 z, F z (pick z)) ≤ flagBudget Z (Fintype.card (J × J)) S.card b t (𝔼 v, w v) := by
    have h := weighted_flags (fun i (x : ↥S) => r i x.val) hr (rowWeight S w)
      (fun x => U x.val) (rowTest S B)
      (fun v => div_nonneg (hw v.val) (by positivity)) (fun _ _ => sq_nonneg _)
      (rowTest_bound S B hB) (fun v => hU _ v.property) hb₀ hb le_rfl
      (fun v => (hm _ v.property).le) (fun v => by rw [sub_zero,hm _ v.property])
      (fun v => hdep _ v.property) ht hs pick
    rw [Fintype.card_coe,rowWeight_sum S w hS,mul_zero,zero_mul,add_zero] at h
    exact h
  obtain ⟨H,h₁,h₂⟩ := max_table F hg
  refine ⟨H,h₁,fun z j k => ?_⟩
  have h := h₂ z (j,k)
  unfold F at h
  rw [rowChange_loss S w (fun v => U v z) hS] at h
  exact h

include hw hS hB hr hU hb₀ hm hdep ht hs in
theorem clipped_comparison {L θ : ℝ} (hL : 0 < L) (hθ : 0 ≤ θ)
    (hb : ∀ v : ↥S, rowWeight S w v * L ≤ b)
    (h₂ : ∀ v ∈ S, (𝔼 z, (U v z)^2) ≤ θ*L) :
    ∃ H : (∀ i, Z i) → ℝ,
      (𝔼 z, H z) ≤ flagBudget Z (Fintype.card (J × J)) S.card b t (𝔼 v, w v) +
        4 * θ * (𝔼 v, w v) ∧
      ∀ z j k, loss w (B j) (B k) ≤ loss (fun v => w v * U v z) (B j) (B k) + H z := by
  let F (z : ∀ i, Z i) (q : J × J) :=
    max 0 (-rowChange (rowWeight S w) (fun v => U v.val z) (rowTest S B q))
  have hg (pick : (∀ i, Z i) → J × J) :
      (𝔼 z, F z (pick z)) ≤ flagBudget Z (Fintype.card (J × J)) S.card b t (𝔼 v, w v) +
        4 * θ * (𝔼 v, w v) := by
    have h := clipped_flags (fun i (x : ↥S) => r i x.val) hr (rowWeight S w)
      (fun x => U x.val) (rowTest S B)
      (fun v => div_nonneg (hw v.val) (by positivity)) (fun _ _ => sq_nonneg _)
      (rowTest_bound S B hB) (fun v => hU _ v.property) hL hb₀ hb hθ
      (fun v => hm _ v.property) (fun v => h₂ _ v.property)
      (fun v => hdep _ v.property) ht hs pick
    rw [Fintype.card_coe,rowWeight_sum S w hS] at h
    exact h
  obtain ⟨H,h₁,hmax⟩ := max_table F hg
  refine ⟨H,h₁,fun z j k => ?_⟩
  have h := hmax z (j,k)
  unfold F at h
  rw [rowChange_loss S w (fun v => U v z) hS,neg_sub] at h
  exact sub_le_iff_le_add'.mp ((max_le_iff.mp h).2)


include hw hS hB hb₀ ht hs in
theorem prime_comparison (α : I → ℝ) (ha : ∀ i, 0 ≤ α i) (hmass : (∑ i, α i) ≤ 1)
    (hinj : ∀ i, α i = 0 ∨ Function.Injective (fun x : ↥S => r i x.val))
    (hb : ∀ v : ↥S, ∀ i, rowWeight S w v * (α i * Fintype.card (Z i)) ≤ b) :
    ∃ H : (∀ i, Z i) → ℝ,
      (𝔼 z, H z) ≤ (Real.log (2 * Fintype.card (J × J)) +
        2*t^2*(4*b)*(4*(𝔼 v, w v))) / t + 4 * (1 - ∑ i, α i) * (𝔼 v, w v) ∧
      ∀ z j k, |loss (fun v => w v * primeDensity r α z v) (B j) (B k) -
        loss w (B j) (B k)| ≤ H z := by
  let F (z : ∀ i, Z i) (q : J × J) :=
    |rowChange (rowWeight S w) (fun v => primeDensity r α z v.val) (rowTest S B q)|
  have hg (pick : (∀ i, Z i) → J × J) :
      (𝔼 z, F z (pick z)) ≤ (Real.log (2 * Fintype.card (J × J)) +
        2*t^2*(4*b)*(4*(𝔼 v, w v))) / t + 4 * (1 - ∑ i, α i) * (𝔼 v, w v) := by
    have h := adaptive_primes (fun i (x : ↥S) => r i x.val) α (rowWeight S w)
      (rowTest S B) hinj
      (fun v => div_nonneg (hw v.val) (by positivity)) (fun _ _ => sq_nonneg _)
      (rowTest_bound S B hB) ha hmass hb₀ hb ht hs pick
    rw [rowWeight_sum S w hS] at h
    exact h
  obtain ⟨H,h₁,h₂⟩ := max_table F hg
  refine ⟨H,h₁,fun z j k => ?_⟩
  have h := h₂ z (j,k)
  unfold F at h
  rw [rowChange_loss S w (primeDensity r α z) hS] at h
  exact h

end SarnakK.RecordFit
