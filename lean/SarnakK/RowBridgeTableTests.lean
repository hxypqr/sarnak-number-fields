module

public import SarnakK.RowBridgeTables

/-!
# Conditional comparisons with an omitted prime or a clipped mark
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators


variable {B V I J : Type} [Fintype B] [Fintype V] [Fintype I] [DecidableEq I]
    {Z : I → Type} [∀ i, Fintype (Z i)]
variable [Nonempty B] [Fintype J] [Nonempty J] [∀ i, Nonempty (Z i)]
    (D : FrozenBook B V I J Z)
    (r : ∀ i, V → Z i) {b t : ℝ} {H : ℕ}
local notation "F" => {i // i ∉ D.keep}

set_option maxHeartbeats 1000000 in
theorem FrozenBook.clipped
    (U : V → (∀ i : F, Z i.val) → ℝ)
    (hr : ∀ a z i, i ∉ D.keep → Function.Injective (fun x : ↥(D.supp a z) => r i x.val))
    (hH : ∀ a z, (D.supp a z).card ≤ H)
    (hU : ∀ v u, 0 ≤ U v u) (hm : ∀ v, (𝔼 u, U v u) = 1)
    (hd : ∀ v u y, (∀ i : F, u i = r i.val v ↔ y i = r i.val v) → U v u = U v y)
    {L θ : ℝ} (hL : 0 < L) (hθ : 0 ≤ θ)
    (h₂ : ∀ v, (𝔼 u, (U v u)^2) ≤ θ * L)
    (hb₀ : 0 ≤ b) (hb : ∀ a z, ∀ v : ↥(D.supp a z), rowWeight (D.supp a z) (D.w a z) v * L ≤ b)
    (ht : 0 < t) (hs : t * (4*b) ≤ 1/2) :
    ∃ g : B → (∀ i, Z i) → ℝ,
      (𝔼 a, 𝔼 z, g a z) ≤
        flagBudget (fun i : F => Z i.val) (Fintype.card (J × J)) H b t 1 + 4*θ ∧
      ∀ a z j k, -D.gap a z (fun v => U v (D.fresh z)) j k ≤ g a z := by
  let P (a : B) (z : (∀ i, Z i)) (q : J × J) := -D.gap a z (fun v => U v (D.fresh z)) q.1 q.2
  let C (a : B) (z : (∀ i, Z i)) := flagBudget (fun i : F => Z i.val) (Fintype.card (J × J))
    (D.supp a z).card b t (𝔼 v, D.w a z v) + 4*θ*(𝔼 v, D.w a z v)
  have he (a : B) (z : (∀ i, Z i)) : ∃ g : (∀ i : F, Z i.val) → ℝ, (𝔼 u, g u) ≤ C a z ∧
      ∀ u q, P a (freeze D.keep z u) q ≤ g (D.fresh u) := by
    obtain ⟨g,hg,hpair⟩ := clipped_comparison (D.supp a z) (fun i : F => r i.val) (D.w a z)
      U (D.word a z) (D.nonneg a z) (D.outside a z) (D.unit a z)
      (fun i => hr a z _ i.property) (fun v _ => hU v) hb₀
      (fun v _ => hm v) (fun v _ => hd v) ht hs hL hθ (hb a z) (fun v _ => h₂ v)
    refine ⟨g,hg,fun u q => ?_⟩
    simp only [P,gap,D.weight_fixed,D.words_fixed,D.fresh_reset,neg_sub]
    exact sub_le_iff_le_add'.mpr (hpair _ _ _)
  obtain ⟨g,hg,hpair⟩ := frozen_fresh_envelope D.keep P C he
  exact ⟨g,hg.trans (flagBudget_average _ _ hb₀ ht hθ (fun a z => 𝔼 v, D.w a z v)
    D.mass hH),fun a z j k => hpair a z (j,k)⟩

omit [Fintype V] [∀ i, Nonempty (Z i)] in
theorem primeDensity_freeze (α : I → ℝ) (S : Finset I) (hα : ∀ i ∈ S, α i = 0)
    (z u : (∀ i, Z i)) : primeDensity r α (freeze S z u) = primeDensity r α u := by
  funext v
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  · rw [hα i hi,zero_mul,zero_mul]
  · rw [freeze_fresh S z u hi]

set_option maxHeartbeats 1000000 in
theorem FrozenBook.primes (α : I → ℝ)
    (ha : ∀ i, 0 ≤ α i) (hm : (∑ i, α i) ≤ 1)
    (hfix : ∀ i ∈ D.keep, α i = 0)
    (hr : ∀ a z i, α i = 0 ∨ Function.Injective (fun x : ↥(D.supp a z) => r i x.val))
    (hb₀ : 0 ≤ b) (hb : ∀ a z, ∀ v : ↥(D.supp a z), ∀ i,
      rowWeight (D.supp a z) (D.w a z) v * (α i * Fintype.card (Z i)) ≤ b)
    (ht : 0 < t) (hs : t * (4*b) ≤ 1/2) :
    ∃ g : B → (∀ i, Z i) → ℝ,
      (𝔼 a, 𝔼 z, g a z) ≤ primeBudget (Fintype.card (J × J)) b t (1 - ∑ i, α i) 1 ∧
      ∀ a z j k, |D.gap a z (primeDensity r α z) j k| ≤ g a z := by
  let P (a : B) (z : (∀ i, Z i)) (q : J × J) := |D.gap a z (primeDensity r α z) q.1 q.2|
  let C (a : B) (z : (∀ i, Z i)) := primeBudget (Fintype.card (J × J)) b t (1 - ∑ i, α i)
    (𝔼 v, D.w a z v)
  have he (a : B) (z : (∀ i, Z i)) : ∃ g : (∀ i, Z i) → ℝ, (𝔼 u, g u) ≤ C a z ∧
      ∀ u q, P a (freeze D.keep z u) q ≤ g u := by
    obtain ⟨g,hg,hpair⟩ := prime_comparison (D.supp a z) r (D.w a z)
      (D.word a z) (D.nonneg a z) (D.outside a z) (D.unit a z)
      hb₀ ht hs α ha hm (hr a z) (hb a z)
    refine ⟨g,hg,fun u q => ?_⟩
    simp only [P,gap,D.weight_fixed,D.words_fixed,primeDensity_freeze r α D.keep hfix]
    exact hpair _ _ _
  obtain ⟨g,hg,hpair⟩ := frozen_envelope (fun _ => D.keep) P C he
  exact ⟨g,hg.trans (primeBudget_average _ hb₀ ht (sub_nonneg.mpr hm)
    (fun a z => 𝔼 v, D.w a z v) D.mass),fun a z j k => hpair a z (j,k)⟩

end SarnakK.RecordFit
