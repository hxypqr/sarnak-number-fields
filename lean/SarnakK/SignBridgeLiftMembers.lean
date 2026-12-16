module

public import SarnakK.SignBridgeLiftList

/-!
# Uniform colour capacity of each cluster union
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype V] [Fintype P]

variable {G H : Graph V P} {χ : P → ℕ} {R : ℕ → Point V P → Point V P → Prop}
    {L : Point V P → Point V P → Prop} {W k J : ℕ}

variable {r d m : ℕ} {c : P} {X : V → Finset ℕ} {x : V} {a : Point V P}

def markPoint (c : P) (x : V) : Point V P := (x,c)

def cleanSet (D : CoverList R r k m) (χ : P → ℕ) (X : V → Finset ℕ)
    (c : P) (x : V) : Finset (Point V P) :=
  (regularUnion (markPoint c) (steps R) 12 r x).filter
    fun a => (x,c) ∉ D.bad ∧ χ a.2 ∉ insert (χ c) (X x)

theorem Frame.in_union (h : Frame G χ R L W k J)
    (ha : a ∈ regularUnion (markPoint c) (steps R) 12 r x) :
    R 51 (x,c) a := by
  obtain ⟨i,hi,S,hs,_,ha⟩ := union_spec ha
  exact h.final (by omega : 4*i ≤ 51) (hs.2 _ hs.1 _ ha)

theorem Frame.union_cap (h : Frame G χ R L W k J)
    (hc : colourCap χ d Finset.univ) (x : V) (c : P) (r : ℕ) :
    colourCap (fun a : Point V P => χ a.2) (d*W)
      (regularUnion (markPoint c) (steps R) 12 r x) := by
  intro n
  let U := @Finset.filter _ (fun p => χ p = n) (fun _ => Classical.propDecidable _) Finset.univ
  have hu : U.card ≤ d := hc n
  let F := fun p => (nearColumn L (x,c) p).image fun y => (y,p)
  refine le_trans (Finset.card_le_card ?_) ((Finset.card_biUnion_le_card_mul U F W
    (fun p _ => Finset.card_image_le.trans (h.cap _ p))).trans (Nat.mul_le_mul_right W hu))
  intro a ha
  obtain ⟨ha,he⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp ha
  have hl := h.direct le_rfl (h.in_union ha)
  exact Finset.mem_biUnion.mpr ⟨a.2,(@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr ⟨Finset.mem_univ _,he⟩,
    Finset.mem_image.mpr ⟨a.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩,rfl⟩⟩

theorem Frame.clean_member (h : Frame G χ R L W k J) {D : CoverList R r k m}
    (ha : a ∈ cleanSet D χ X c x) :
    χ a.2 ≠ χ c ∧ χ a.2 ∉ X x ∧ R 51 (x,c) a := by
  obtain ⟨ha,_,ht⟩ := Finset.mem_filter.mp ha
  rw [Finset.mem_insert,not_or] at ht
  exact ⟨ht.1,ht.2,h.in_union ha⟩

theorem Frame.clean_clique (h : Frame G χ R L W k J) (D : CoverList R r k m) :
    Clique (R 51) (cleanSet D χ X c x) := by
  intro a ha b hb
  obtain ⟨ha,hx,_⟩ := Finset.mem_filter.mp ha
  exact h.regular D (z := markPoint c) (x := x) hx a ha b (Finset.mem_filter.mp hb).1

end SarnakK.SimLift
