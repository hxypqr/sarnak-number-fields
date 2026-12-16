module

public import SarnakK.CoverMultiplicity

/-!
# Charging packing overlaps directly to the selected clusters
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet

variable {α : Type} {G : Finset (Finset α)} {E : Finset α → Finset α} {k m : ℕ}

def nearby (G : Finset (Finset α)) (E : Finset α → Finset α) (T : Finset α) :=
  G.filter (fun U => (E T ∩ E U).Nonempty)

theorem thin_near (h : ∀ T ∈ G, (nearby G E T).card ≤ m) :
    (thinOverlap G E k).card ≤ G.card * (m*k) := by
  let f (T U : Finset α) := if (E T ∩ E U).card < k then E T ∩ E U else ∅
  have hs : thinOverlap G E k ⊆ G.biUnion fun T => (nearby G E T).biUnion (f T) := by
    intro x hx
    obtain ⟨T,hT,U,hU,hk,ha,hb⟩ := thinOverlap_iff.mp hx
    have hxu := Finset.mem_inter.mpr ⟨ha,hb⟩
    exact Finset.mem_biUnion.mpr ⟨T,hT,Finset.mem_biUnion.mpr
      ⟨U,Finset.mem_filter.mpr ⟨hU,⟨x,hxu⟩⟩,by simpa only [f,ite_eq_left hk] using hxu⟩⟩
  refine (Finset.card_le_card hs).trans (Finset.card_biUnion_le_card_mul _ _ _ ?_)
  intro T ht
  refine le_trans (Finset.card_biUnion_le_card_mul _ _ _ ?_) (Nat.mul_le_mul_right k (h T ht))
  intro U _
  unfold f
  split
  · exact le_of_lt (by assumption)
  simp

theorem cost_near (h : ∀ T ∈ G, (nearby G E T).card ≤ m)
    (hsub : ∀ T ∈ G, T ⊆ E T)
    (hgap : ∀ T ∈ G, ∀ U ∈ G, T ≠ U → (T ∩ U).card < k) :
    overlapCost G ≤ G.card * (m*k) := by
  unfold overlapCost
  refine (Finset.sum_le_sum (g := fun _ => m*k) ?_).trans_eq (by simp)
  intro T ht
  let H := (G.erase T).filter (fun U => (T ∩ U).Nonempty)
  have hn : H ⊆ nearby G E T := by
    intro U hu
    obtain ⟨hU,x,hx⟩ := Finset.mem_filter.mp hu
    have hu' := (Finset.mem_erase.mp hU).2
    obtain ⟨ha,hb⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_filter.mpr ⟨hu',x,Finset.mem_inter.mpr ⟨hsub _ ht ha,hsub _ hu' hb⟩⟩
  have he : ∑ U ∈ H, (T ∩ U).card = ∑ U ∈ G.erase T, (T ∩ U).card := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro U hU hh
    exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp
      (fun hx => hh (Finset.mem_filter.mpr ⟨hU,hx⟩)))
  rw [← he]
  refine (Finset.sum_le_sum (g := fun _ => k) ?_).trans ?_
  · intro U hu
    obtain ⟨hne,hU⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hu).1
    exact (hgap T ht U hU hne.symm).le
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right k ((Finset.card_le_card hn).trans (h T ht))

theorem packing_count (U : Finset α) {r : ℕ} (hu : ∀ T ∈ G, T ⊆ U)
    (hr : ∀ T ∈ G, r ≤ T.card) (he : overlapCost G ≤ G.card*(m*k))
    (ht : 2*(m*k) ≤ r) :
    G.card*r ≤ 2*U.card ∧ overlapCost G ≤ U.card := by
  have hn : G.card*r ≤ ∑ T ∈ G, T.card := by
    simpa using Finset.sum_le_sum (s := G) (f := fun _ => r) hr
  have hl := hn.trans (family_size U G hu)
  have hh := Nat.mul_le_mul_left G.card ht
  constructor <;> linarith only [he,hl,hh]

end SarnakK.SimLift
