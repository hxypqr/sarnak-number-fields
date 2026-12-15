module

public import SarnakK.OverlapUnique
public import SarnakK.OverlapGraph

/-!
# Counting possible overlaps

In the separated regime each first vertex and second prime label
specify at most one second centre. This bounds the number of candidate
edges and the repeated-label contribution independently of the size of
the ambient lattice. The sum of the errors on removing the mark remains
visible in the final estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical NumberField BigOperators

variable {α X L : Type} [Fintype α] [Fintype X]
    {v : α → X → ℂ} {lab : α → L}

def UniqueTargets (v : α → X → ℂ) (lab : α → L) : Prop :=
  ∀ a b c, (a,b) ∈ active v → (a,c) ∈ active v → lab b = lab c → b = c

theorem target_count (ht : UniqueTargets v lab) (P : Finset L) (hp : ∀ a, lab a ∈ P) :
    (active v).card ≤ Fintype.card α * P.card := by
  rw [← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun e : α × α => (e.1, lab e.2))
    (fun e _ => Finset.mem_product.mpr ⟨Finset.mem_univ _, hp e.2⟩) ?_
  rintro ⟨a,b⟩ hab ⟨a',c⟩ hac he
  have heq : a = a' := congrArg Prod.fst he
  subst a'
  exact Prod.ext rfl (ht a b c hab hac (congrArg Prod.snd he))

theorem repeated_le (ht : UniqueTargets v lab) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ e ∈ active v, ‖plain v e‖ ≤ M) :
    repeated v lab ≤ Fintype.card α * M := by
  let S := (active v).filter fun e => lab e.1 = lab e.2
  have hs : S.card ≤ Fintype.card α := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _) ?_
    rintro ⟨a,b⟩ hab ⟨a',c⟩ hac he
    change a = a' at he
    subst a'
    obtain ⟨hb,he₁⟩ := Finset.mem_filter.mp hab
    obtain ⟨hc,he₂⟩ := Finset.mem_filter.mp hac
    exact Prod.ext rfl (ht a b c hb hc (he₁.symm.trans he₂))
  unfold repeated
  rw [← Finset.sum_filter]
  calc
    _ ≤ ∑ _e ∈ S, M := Finset.sum_le_sum fun e he => hbound e (Finset.mem_filter.mp he).1
    _ = (S.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hM

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem unique_of_spacing (p z : α → 𝓞 K) (m : X → 𝓞 K) {Q h r H : ℝ}
    (hr : 0 < r) (hgap : 4 * Q * h < r * H)
    (hp : ∀ a, ∀ φ : K →+* ℂ, ‖φ (p a : K)‖ ≤ Q)
    (hl : ∀ a, ∀ φ : K →+* ℂ, r ≤ ‖φ (p a : K)‖)
    (hinj : ∀ a b, p a = p b → z a = z b → a = b)
    (hsep : ∀ b c, z b ≠ z c → ∃ φ : K →+* ℂ, H ≤ ‖φ (z b : K) - φ (z c : K)‖)
    (hs : ∀ a x, v a x ≠ 0 → ∀ φ : K →+* ℂ,
      ‖φ ((p a * m x : 𝓞 K) : K) - φ (z a : K)‖ ≤ h) : UniqueTargets v p := by
  intro a b c hb hc he
  exact hinj b c he (overlap_unique_of_support v p z m hr hl hp hgap hs
    (a := a) he (hsep b c) (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hc).2)

theorem count_bound (ht : UniqueTargets v lab) (P : Finset L) (hp : ∀ a, lab a ∈ P)
    (ν : X → ℝ) (u : X → ℂ) (hν : ∀ x, 0 ≤ ν x)
    (hu : ∀ x, ‖u x‖ ≤ 1) {τ M : ℝ} (hτ : 0 ≤ τ) (hM : 0 ≤ M)
    (hbound : ∀ e ∈ active v, ‖plain v e‖ ≤ M) :
    ‖∑ x, (ν x : ℂ) * u x * (∑ a, v a x)‖ ^ 2 ≤ (∑ x, ν x) *
      ((∑ e ∈ active v, ‖weighted v ν e - plain v e‖) + Fintype.card α * M +
        ((Fintype.card α : ℝ) * P.card) * τ + (graph v lab τ).card * M) := by
  have hc : ((active v).card : ℝ) ≤ (Fintype.card α : ℝ) * P.card := by
    exact_mod_cast target_count ht P hp
  refine (edge_bound v lab ν u hν hu hτ
    (fun e he => hbound e (Finset.mem_filter.mp he).1)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add le_rfl (repeated_le ht hM hbound))
      (mul_le_mul_of_nonneg_right hc hτ)) le_rfl) (Finset.sum_nonneg fun i _ => hν i)

end SarnakK.Overlap
