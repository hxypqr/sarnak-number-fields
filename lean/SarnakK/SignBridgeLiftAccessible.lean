module

public import SarnakK.SignBridgeLiftProjected

/-!
# Deleting the unreached graph under a spectral majorant
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} [Fintype P] {S I : Finset V} {G H : Graph ↥I P}
    {M N : ℝ}

omit [Fintype P] in
theorem OnVertices.weaken {T : Finset V} (h : OnVertices G T) (ht : T ⊆ S) :
    OnVertices G S :=
  fun e he => ⟨ht (h e he).1,ht (h e he).2⟩

omit [Fintype P] in
theorem OnVertices.support {A : Finset ↥S} (h : OnVertices G (A.image Subtype.val))
    (x y : ↥S) (hp : 0 < labelKernel G projected S M N x y) : x ∈ A ∧ y ∈ A := by
  have hu : 0 < labelsOn G projected S x y := by
    by_contra! huh
    rw [labelKernel,Nat.eq_zero_of_le_zero huh,Nat.cast_zero,mul_zero] at hp
    exact lt_irrefl _ hp
  obtain ⟨e,he⟩ := Finset.card_pos.mp hu
  obtain ⟨he,hx,hy⟩ := Finset.mem_filter.mp he
  obtain ⟨ha,hb⟩ := h e he
  rw [hx] at ha
  rw [hy] at hb
  simpa using And.intro ha hb

def accessible (H K : Graph ↥I P) (M N : ℝ) (A B : Finset ↥S) :=
  B.filter ((spread (labelKernel K projected S M N))^[6] (reached (labelsOn H projected S) A 4))

omit [Fintype P] in
theorem Simple.restrict (h : Simple G) (T : Finset V) : Simple (induced G projected T) := by
  refine ⟨fun a b c hb hc => h.unique a b c (Finset.mem_filter.mp hb).1
    (Finset.mem_filter.mp hc).1,?_⟩
  intro a b hab
  obtain ⟨he,ha,hb⟩ := Finset.mem_filter.mp hab
  exact Finset.mem_filter.mpr ⟨h.symmetric a b he,hb,ha⟩

omit [Fintype P] in
theorem induced_vertices (G : Graph ↥I P) (T : Finset V) :
    OnVertices (induced G projected T) T := fun _ he => (Finset.mem_filter.mp he).2

end SarnakK.SimLift
