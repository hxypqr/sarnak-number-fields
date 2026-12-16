module

public import SarnakK.SignBridgeLiftPicked
public import SarnakK.SignBridgeLiftReady
public import SarnakK.SignBridgeLiftAccessible

/-!
# The stored cluster at a vertex of a surviving labelled edge
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype P] {S I : Finset V} {G H : Graph ↥I P}
    {M N : ℝ}

variable {χ : P → ℕ} {R : ℕ → Point ↥I P → Point ↥I P → Prop}
    {L : Point ↥I P → Point ↥I P → Prop} {W k J m r j b d : ℕ} {c : P}
    {X : ↥I → Finset ℕ} {σ t₀ t β C ε δ : ℝ}
    {U V' : Finset ↥S} {Z : ℕ → Finset ↥S}

set_option maxHeartbeats 1100000 in
theorem Frame.pick_on_reached (h : Frame G χ R L W k J)
    (F : Fee (Fintype.card P) W k J b d σ t₀ t β C ε δ)
    (D : CoverList R F.r k F.m) (hc : colourCap χ d Finset.univ)
    (hX : ∀ x, (X x).card ≤ b) (hs : S ⊆ I) (M : ℝ) (A B : Finset ↥S)
    (ha : ∀ x ∈ A, stored (cluster (markedAt hs c) (steps R)) 0 (σ*Fintype.card P) x) :
    let H := retained G χ X D F.j F.u c
    let K := retained G χ X D F.j F.v c
    let T := accessible H K M (Fintype.card P) A B
    Picked G (induced K projected (T.image Subtype.val)) χ X (R 51) c (cleanSet D χ X c) := by
  intro H K T
  refine h.picked F D hc hX (Finset.filter_subset _ _) ?_
  intro e he
  obtain ⟨x,hx,ex⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).2.1
  have hu := mul_nonneg F.seeds (Nat.cast_nonneg (α := ℝ) (Fintype.card P))
  have hh := lift_storage hu F.upos F.ule F.vpos F.vle F.store
    (labelsOn H projected S) (h.positive_edge hs F.pair F.upos F.large)
    (labelKernel K projected S M (Fintype.card P)) (h.positive_reverse hs F.pair F.vpos F.small)
    A ha x (Finset.mem_filter.mp hx).2
  have heq : e.1.1 = put hs x := Subtype.ext ex.symm
  rw [heq]
  exact hh

end SarnakK.SimLift
