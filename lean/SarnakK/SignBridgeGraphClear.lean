module

public import SarnakK.OverlapCounting

/-!
# Deleting exceptional labels at either end of a symmetric overlap graph
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped BigOperators ComplexConjugate Classical

variable {ι β X : Type} [Fintype ι] [Fintype X] {P : Finset β}
    {v : ι × ↥P → X → ℂ} {E : Finset ((ι × ↥P) × (ι × ↥P))}
    {bad : ι → Finset β} {M : ℕ}

def hitLeft (E : Finset ((ι × ↥P) × (ι × ↥P))) (bad : ι → Finset β) :=
  E.filter fun e => e.1.2.val ∈ bad e.1.1

def clearMarks (E : Finset ((ι × ↥P) × (ι × ↥P))) (bad : ι → Finset β) :=
  E.filter fun e => e.1.2.val ∉ bad e.1.1 ∧ e.2.2.val ∉ bad e.2.1

theorem hitLeft_card (ht : UniqueTargets v (fun a => a.2.val)) (he : E ⊆ active v)
    (hb : ∀ i, (bad i).card ≤ M) :
    (hitLeft E bad).card ≤ Fintype.card ι * M * P.card := by
  let U := Finset.univ.biUnion fun i => (bad i).image fun b => (i,b)
  have hu : U.card ≤ Fintype.card ι * M := by
    rw [← Finset.card_univ]
    exact Finset.card_biUnion_le_card_mul _ _ _
      (fun i _ => Finset.card_image_le.trans (hb i))
  refine le_trans ?_ (Nat.mul_le_mul_right P.card hu)
  rw [← Finset.card_product]
  let f (e : (ι × ↥P) × (ι × ↥P)) := ((e.1.1,e.1.2.val),e.2.2.val)
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro e h
    exact Finset.mem_product.mpr ⟨Finset.mem_biUnion.mpr
      ⟨e.1.1,Finset.mem_univ _,Finset.mem_image_of_mem _ (Finset.mem_filter.mp h).2⟩,
      e.2.2.property⟩
  rintro ⟨a,b⟩ h ⟨c,d⟩ h' heq
  have ha : a = c := Prod.ext (congrArg (fun z => z.1.1) heq)
    (Subtype.ext (congrArg (fun z => z.1.2) heq))
  subst c
  exact Prod.ext rfl (ht a b d (he (Finset.mem_filter.mp h).1)
    (he (Finset.mem_filter.mp h').1) (congrArg Prod.snd heq))

theorem clearMarks_cost (ht : UniqueTargets v (fun a => a.2.val)) (he : E ⊆ active v)
    (hs : ∀ e ∈ E, e.swap ∈ E) (hb : ∀ i, (bad i).card ≤ M) :
    E.card ≤ (clearMarks E bad).card + 2*(Fintype.card ι * M * P.card) := by
  have hh := hitLeft_card ht he hb
  have h : E ⊆ clearMarks E bad ∪ (hitLeft E bad ∪ (hitLeft E bad).image Prod.swap) := by
    intro e hE
    by_cases h₁ : e.1.2.val ∈ bad e.1.1
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hE,h₁⟩))
    by_cases h₂ : e.2.2.val ∈ bad e.2.1
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e.swap,Finset.mem_filter.mpr ⟨hs _ hE,h₂⟩,Prod.swap_swap e⟩))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hE,h₁,h₂⟩)
  refine (Finset.card_le_card h).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ?_ _))
  rw [two_mul]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hh (Finset.card_image_le.trans hh))

end SarnakK.Overlap
