module

public import SarnakK.SignBridgeLiftRounds
public import SarnakK.SignBridgeLiftWalks

/-!
# Kernel identities for the graph on reached vertices
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open RobustSet Overlap

variable {V P : Type} {S I : Finset V} {G H : Graph ↥I P}
    {M N : ℝ}

def projected (a : Point ↥I P) := a.1.val

def OnVertices (G : Graph ↥I P) (A : Finset V) : Prop :=
  ∀ e ∈ G, projected e.1 ∈ A ∧ projected e.2 ∈ A

theorem OnVertices.mono (h : OnVertices G S) (hs : H ⊆ G) : OnVertices H S :=
  fun e he => h e (hs he)

theorem OnVertices.induced_eq (h : OnVertices G S) : induced G projected S = G :=
  Finset.filter_true_of_mem h

theorem image_sub (U : Finset ↥S) : U.image Subtype.val ⊆ S := by
  intro x hx
  obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
  exact y.property

theorem kernel_induced (G : Graph ↥I P) (U : Finset ↥S) (M N : ℝ) :
    labelKernel (induced G projected (U.image Subtype.val)) projected S M N =
      onSet (labelKernel G projected S M N) U := by
  funext x y
  have hf (t : ↥S) : t.val ∈ U.image Subtype.val ↔ t ∈ U := by
    simp
  by_cases h : x ∈ U ∧ y ∈ U
  · rw [onSet_eq _ h.1 h.2]
    have he : bundle (induced G projected (U.image Subtype.val)) projected x.val y.val =
        bundle G projected x.val y.val := by
      ext e
      simp only [bundle,induced,Finset.mem_filter]
      constructor
      · exact fun t => ⟨t.1.1,t.2⟩
      rintro ⟨he,hx,hy⟩
      exact ⟨⟨he,hx.symm ▸ (hf x).mpr h.1,hy.symm ▸ (hf y).mpr h.2⟩,hx,hy⟩
    unfold labelKernel labelsOn edgeCount
    rw [he]
  have he : bundle (induced G projected (U.image Subtype.val)) projected x.val y.val = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro e he
    obtain ⟨he,hx,hy⟩ := Finset.mem_filter.mp he
    obtain ⟨_,ht,hu⟩ := Finset.mem_filter.mp he
    exact h ⟨(hf x).mp (hx ▸ ht),(hf y).mp (hy ▸ hu)⟩
  simp only [onSet,ite_eq_right h,labelKernel,labelsOn,edgeCount,he,Finset.card_empty,
    Nat.cast_zero,mul_zero]

theorem kernel_missing (h : OnVertices G S) (hs : H ⊆ G) (hM : 0 < M) (hN : 0 < N)
    (δ : ℝ) :
    (1/M * ∑ x, 1/M * ∑ y, (labelKernel G projected S M N x y -
      labelKernel H projected S M N x y)) ≤ δ ↔
      ((G \ H).card:ℝ) ≤ δ*M*N^2 := by
  have hd := h.mono (H := G \ H) Finset.sdiff_subset
  simp_rw [kernel_diff projected S hs]
  rw [← Finset.mul_sum,kernel_sum]
  apply Iff.trans _ (show 1/M * (1/M * (M/N^2*((G \ H).card:ℝ))) ≤ δ ↔
      ((G \ H).card:ℝ) ≤ δ*M*N^2 by field_simp)
  apply iff_of_eq
  congr 6
  convert hd.induced_eq using 1
  congr!

end SarnakK.SimLift
