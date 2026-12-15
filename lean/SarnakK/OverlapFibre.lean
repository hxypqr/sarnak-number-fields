module

public import SarnakK.OverlapCounting

/-!
# Overlaps whose labels lie over the same rational prime

Uniqueness fixes the target for a given *element* label, not for
a rational prime. Estimate the cost of the latter collisions by the
size of each fibre. Keeping this cost inside the energy bound also
accounts for pairs with identical element labels.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical BigOperators

variable {α X L R : Type} [Fintype α] [Fintype X]
    {v : α → X → ℂ} {p : α → L} {P : Finset L} {D : ℕ}

theorem graph_spec {lab : α → L} {τ : ℝ} {e : α × α} :
    e ∈ graph v lab τ ↔ e ∈ active v ∧ lab e.1 ≠ lab e.2 ∧ τ ≤ ‖plain v e‖ :=
  Finset.mem_filter

variable [DecidableEq R]

theorem fibre_count (ht : UniqueTargets v p) (hp : ∀ a, p a ∈ P)
    (l : L → R) (hf : ∀ q ∈ P, (P.filter fun r => l r = l q).card ≤ D) :
    ((active v).filter fun e => l (p e.1) = l (p e.2)).card ≤ Fintype.card α * D := by
  let F (a : α) := ({a} : Finset α) ×ˢ (P.filter fun r => l r = l (p a))
  have hF (a : α) (_ : a ∈ Finset.univ) : (F a).card ≤ D := by
    unfold F
    rw [Finset.card_product, Finset.card_singleton, one_mul]
    exact hf _ (hp a)
  refine le_trans ?_ (show (Finset.univ.biUnion F).card ≤ Fintype.card α * D from
    Finset.card_biUnion_le_card_mul _ _ D hF)
  refine Finset.card_le_card_of_injOn (fun e : α × α => (e.1, p e.2)) ?_ ?_
  · intro e he
    exact Finset.mem_biUnion.mpr ⟨e.1, Finset.mem_univ _, Finset.mem_product.mpr
      ⟨Finset.mem_singleton_self _, Finset.mem_filter.mpr ⟨hp _, (Finset.mem_filter.mp he).2.symm⟩⟩⟩
  · rintro ⟨a,b⟩ hab ⟨a',c⟩ hac he
    have heq : a = a' := congrArg Prod.fst he
    subst a'
    exact Prod.ext rfl (ht a b c (Finset.mem_filter.mp hab).1 (Finset.mem_filter.mp hac).1
      (congrArg Prod.snd he))

theorem fibre_cost (ht : UniqueTargets v p) (hp : ∀ a, p a ∈ P)
    (l : L → R) (hf : ∀ q ∈ P, (P.filter fun r => l r = l q).card ≤ D)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ e ∈ active v, ‖plain v e‖ ≤ M) :
    repeated v (l ∘ p) ≤ ((Fintype.card α : ℝ) * D) * M := by
  let S := (active v).filter fun e => l (p e.1) = l (p e.2)
  have hc : (S.card : ℝ) ≤ (Fintype.card α : ℝ) * D := by
    exact_mod_cast fibre_count ht hp l hf
  have heq : repeated v (l ∘ p) = ∑ e ∈ S, ‖plain v e‖ := by
    unfold repeated S
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : l (p e.1) = l (p e.2)
    · simp only [Function.comp_apply, he, ↓reduceIte]
    · simp only [Function.comp_apply, he, ↓reduceIte]
  rw [heq]
  calc
    _ ≤ ∑ _e ∈ S, M := Finset.sum_le_sum fun e he => hbound e (Finset.mem_filter.mp he).1
    _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hM

/-- Use the coarser labels for the edge predicate but the original
labels for counting possible targets. -/
theorem fibre_energy (ht : UniqueTargets v p) (hp : ∀ a, p a ∈ P)
    (l : L → R) (hf : ∀ q ∈ P, (P.filter fun r => l r = l q).card ≤ D)
    (ν : X → ℝ) (u : X → ℂ) (hν : ∀ x, 0 ≤ ν x) (hu : ∀ x, ‖u x‖ ≤ 1)
    {τ M : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M) (hbound : ∀ e ∈ active v, ‖plain v e‖ ≤ M) :
    ‖∑ x, (ν x : ℂ) * u x * (∑ a, v a x)‖ ^ 2 ≤ (∑ x, ν x) *
      ((∑ e ∈ active v, ‖weighted v ν e - plain v e‖) + ((Fintype.card α : ℝ) * D) * M +
        ((Fintype.card α : ℝ) * P.card) * τ + (graph v (l ∘ p) τ).card * M) := by
  have hc : ((active v).card : ℝ) ≤ (Fintype.card α : ℝ) * P.card := by
    exact_mod_cast target_count ht P hp
  refine (edge_bound v (l ∘ p) ν u hν hu hτ
    (fun e he => hbound e (graph_spec.mp he).1)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add le_rfl (fibre_cost ht hp l hf hM hbound))
      (mul_le_mul_of_nonneg_right hc hτ)) le_rfl) (Finset.sum_nonneg fun i _ => hν i)

end SarnakK.Overlap
