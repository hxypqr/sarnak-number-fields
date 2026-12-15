module

public import SarnakK.OverlapCounting

/-!
# Pruning the labelled overlap graph

The vertex set for the degree calculation consists of centres. An edge
retains both prime labels, even when several edges join the same two
centres. Maximizing edge count minus a vertex penalty implements the
initial pruning in the manuscript's robust-set argument.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped Classical

variable {α V : Type}

/-- Restrict both endpoints, without projecting away the labels. -/
def induced (E : Finset (α × α)) (z : α → V) (S : Finset V) : Finset (α × α) :=
  E.filter fun e => z e.1 ∈ S ∧ z e.2 ∈ S

/-- All directed edges from the centre x in the induced graph. -/
def outgoing (E : Finset (α × α)) (z : α → V) (S : Finset V) (x : V) :
    Finset (α × α) :=
  (induced E z S).filter fun e => z e.1 = x

theorem erase_edge_cost (E : Finset (α × α)) (z : α → V)
    (hsym : ∀ a b, (a,b) ∈ E → (b,a) ∈ E) (S : Finset V) (x : V) :
    (induced E z S).card ≤
      (induced E z (S.erase x)).card + 2 * (outgoing E z S x).card := by
  let R := induced E z (S.erase x)
  let F := outgoing E z S x
  have hsub : induced E z S ⊆ R ∪ (F ∪ F.image Prod.swap) := by
    rintro ⟨a,b⟩ he
    obtain ⟨hab, ha, hb⟩ := Finset.mem_filter.mp he
    by_cases hx : z a = x
    · exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
        (.inl (Finset.mem_filter.mpr ⟨he, hx⟩))))
    by_cases hy : z b = x
    · have hf : (b,a) ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨hsym a b hab, hb, ha⟩, hy⟩
      exact Finset.mem_union.mpr (.inr (Finset.mem_union.mpr
        (.inr (Finset.mem_image.mpr ⟨(b,a), hf, rfl⟩))))
    exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr
      ⟨hab, Finset.mem_erase.mpr ⟨hx,ha⟩, Finset.mem_erase.mpr ⟨hy,hb⟩⟩))
  calc
    _ ≤ (R ∪ (F ∪ F.image Prod.swap)).card := Finset.card_le_card hsub
    _ ≤ R.card + (F ∪ F.image Prod.swap).card := Finset.card_union_le _ _
    _ ≤ R.card + (F.card + (F.image Prod.swap).card) :=
      add_le_add le_rfl (Finset.card_union_le _ _)
    _ ≤ R.card + (F.card + F.card) :=
      add_le_add le_rfl (add_le_add le_rfl Finset.card_image_le)
    _ = _ := by rw [two_mul]

/-- At cost at most 2d per removed centre one obtains minimum labelled
outdegree d. The real threshold need not be integral. -/
theorem prune_edges (E : Finset (α × α)) (z : α → V) (A : Finset V)
    (hsym : ∀ a b, (a,b) ∈ E → (b,a) ∈ E) (hz : ∀ a, z a ∈ A)
    {d : ℝ} (hd : 0 ≤ d) (hmass : 2 * d * A.card < (E.card : ℝ)) :
    ∃ S ⊆ A, S.Nonempty ∧
      (E.card : ℝ) - 2 * d * A.card ≤ (induced E z S).card - 2 * d * S.card ∧
      ∀ x ∈ S, d ≤ ((outgoing E z S x).card : ℝ) := by
  let score (S : Finset V) := ((induced E z S).card : ℝ) - 2 * d * S.card
  have ha : A ∈ A.powerset := Finset.mem_powerset.mpr (fun _ h => h)
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image A.powerset score ⟨A,ha⟩
  have hsub : S ⊆ A := Finset.mem_powerset.mp hS
  have hgain := hmax A ha
  have hall : induced E z A = E := by
    ext e
    exact ⟨fun h => (Finset.mem_filter.mp h).1,
      fun h => Finset.mem_filter.mpr ⟨h,hz _,hz _⟩⟩
  unfold score at hgain
  rw [hall] at hgain
  refine ⟨S,hsub,?_,hgain,?_⟩
  · have hpos : 0 < ((induced E z S).card : ℝ) :=
      lt_of_lt_of_le ((sub_pos.mpr hmass).trans_le hgain)
        (sub_le_self _ (mul_nonneg (by positivity) (Nat.cast_nonneg _)))
    obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hpos)
    exact ⟨z e.1, (Finset.mem_filter.mp he).2.1⟩
  · intro x hx
    have hdrop := hmax (S.erase x)
      (Finset.mem_powerset.mpr ((Finset.erase_subset x S).trans hsub))
    unfold score at hdrop
    have hc : (S.card : ℝ) = ((S.erase x).card : ℝ) + 1 := by
      exact_mod_cast (Finset.card_erase_add_one hx).symm
    have hl : ((induced E z S).card : ℝ) ≤
        ((induced E z (S.erase x)).card : ℝ) + 2 * (outgoing E z S x).card := by
      exact_mod_cast erase_edge_cost E z hsym S x
    rw [hc] at hdrop
    linarith only [hl,hdrop]

variable {X L : Type} [Fintype α] [Fintype X]

theorem prune_graph (v : α → X → ℂ) (lab : α → L) (τ : ℝ)
    (z : α → V) (A : Finset V) (hz : ∀ a, z a ∈ A)
    {d : ℝ} (hd : 0 ≤ d) (hmass : 2 * d * A.card < ((graph v lab τ).card : ℝ)) :
    ∃ S ⊆ A, S.Nonempty ∧
      ((graph v lab τ).card : ℝ) - 2 * d * A.card ≤
        (induced (graph v lab τ) z S).card - 2 * d * S.card ∧
      ∀ x ∈ S, d ≤ ((outgoing (graph v lab τ) z S x).card : ℝ) :=
  prune_edges _ z A (fun _ _ h => symmetric v lab h) hz hd hmass

end SarnakK.Overlap
