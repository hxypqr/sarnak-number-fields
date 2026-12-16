module

public import SarnakK.RealizeKPairMatrix

/-!
# Both surjective projections force a graph of bounded height

The rational matrix and its inverse have separate common denominators,
each polynomial in the height of the subgroup plane.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev Matrix GraphLie
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D B : ℕ} {h : NilSize M s D}
    {j : Fin p.dim} {J : Subgroup (M.G × M.G)} {A C : Matrix (Fin p.dim) (Fin p.dim) ℤ}

theorem Blocks.left_injective (hB : Blocks h J B A C) (hl : OntoLeft J) :
    Function.Injective (integerRows A).mulVec :=
  by
    change Function.Injective (integerRows A).mulVecLin
    exact LinearMap.injective_iff_surjective.mpr (hB.left_onto hl)

theorem Blocks.unique (hB : Blocks h J B A C) (hl : OntoLeft J)
    {x y z : M.G} (hy : (x,y) ∈ J) (hz : (x,z) ∈ J) : y = z := by
  obtain ⟨u,hu,hu'⟩ := (hB.range _ _).mp hy
  obtain ⟨v,hv,hv'⟩ := (hB.range _ _).mp hz
  have huv := hB.left_injective hl (hu.trans hv.symm)
  exact (logarithm h).injective (hu'.symm.trans (huv.symm ▸ hv'))

theorem Blocks.equiv (hB : Blocks h J B A C) (hj : ∀ i, i ≤ j)
    (hs : SingleCenter M j) (hl : OntoLeft J) (hr : OntoRight J) (hf : Free M j J) :
    ∃ φ : M.G ≃* M.G, ∀ x y, (x,y) ∈ J ↔ φ y = x := by
  choose f hfr using hr
  have ht (x y : M.G) : (x,y) ∈ J ↔ f y = x :=
    ⟨fun hm => hf.unique h hj hs hl (hfr y) hm,fun he => he ▸ hfr y⟩
  have hi : Function.Injective f := fun y z he => hB.unique hl (hfr y) ((ht _ z).mpr he.symm)
  have ho : Function.Surjective f := by
    intro x
    obtain ⟨y,hy⟩ := hl x
    exact ⟨y,(ht x y).mp hy⟩
  refine ⟨{ toEquiv := Equiv.ofBijective f ⟨hi,ho⟩
            map_mul' := ?_ },ht⟩
  intro x y
  exact (ht _ _).mp (J.mul_mem (hfr x) (hfr y))

def Implements (h : NilSize M s D) (φ : M.G ≃* M.G)
    (P : Matrix (Fin p.dim) (Fin p.dim) ℚ) :=
  ∀ y, logarithm h (φ y) = realRows P *ᵥ logarithm h y

def graphBound (r B : ℕ) := heightCost r (B^(r+r+1))

theorem RationalPlane.graph (hp : RationalPlane h J B) (hb : 1 ≤ B) (hj : ∀ i, i ≤ j)
    (hs : SingleCenter M j) (hl : OntoLeft J) (hr : OntoRight J) (hf : Free M j J) :
    ∃ φ : M.G ≃* M.G, (∀ x y, (x,y) ∈ J ↔ φ y = x) ∧
      (∃ P, HasHeight P (graphBound p.dim B) ∧ Implements h φ P) ∧
      (∃ Q, HasHeight Q (graphBound p.dim B) ∧ Implements h φ.symm Q) := by
  obtain ⟨A,C,hB⟩ := hp.square hj hs hl hr hf
  obtain ⟨φ,hφ⟩ := hB.equiv hj hs hl hr hf
  obtain ⟨P,hP,hP'⟩ := graph_matrix A C (hB.right_injective hj hs hl hf)
    (Nat.one_le_pow _ _ hb) hB.left hB.right
  obtain ⟨Q,hQ,hQ'⟩ := graph_matrix C A (hB.left_injective hl)
    (Nat.one_le_pow _ _ hb) hB.right hB.left
  rw [Fintype.card_fin] at hP hQ
  refine ⟨φ,hφ,⟨P,hP,?_⟩,Q,hQ,?_⟩
  · intro y
    obtain ⟨v,hv,hv'⟩ := (hB.range _ _).mp ((hφ _ y).mpr rfl)
    rw [← hv,← hv',Matrix.mulVec_mulVec,hP']
  intro x
  obtain ⟨v,hv,hv'⟩ := (hB.range _ _).mp ((hφ x _).mpr (φ.apply_symm_apply _))
  rw [← hv,← hv',Matrix.mulVec_mulVec,hQ']

theorem Implements.unique {φ ψ : M.G ≃* M.G} {P : Matrix (Fin p.dim) (Fin p.dim) ℚ}
    (hφ : Implements h φ P) (hψ : Implements h ψ P) : φ = ψ := by
  ext y
  exact (logarithm h).injective ((hφ y).trans (hψ y).symm)

end SarnakK.PrimeTransfer.MarkWave.NilPair
