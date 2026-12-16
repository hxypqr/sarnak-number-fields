module

public import SarnakK.RealizeKPairBasis

/-!
# The second coordinate projection is a linear isomorphism

The kernel argument and the logarithm convert surjectivity of
the two group projections into a square invertible integer block.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev Matrix
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p} {s D B : ℕ} {h : NilSize M s D}
    {j : Fin p.dim} {J : Subgroup (M.G × M.G)} {L : Type} [Fintype L]



structure Blocks (h : NilSize M s D) (J : Subgroup (M.G × M.G)) (B : ℕ)
    (A C : Matrix (Fin p.dim) L ℤ) : Prop where
  left : ∀ i k, (A i k).natAbs ≤ B
  right : ∀ i k, (C i k).natAbs ≤ B
  injective : ∀ x y : L → ℝ, integerRows A *ᵥ x = integerRows A *ᵥ y →
    integerRows C *ᵥ x = integerRows C *ᵥ y → x = y
  range : ∀ x y, (x,y) ∈ J ↔ ∃ v : L → ℝ, integerRows A *ᵥ v = logarithm h x ∧
    integerRows C *ᵥ v = logarithm h y

theorem RationalPlane.blocks (hp : RationalPlane h J B) :
    ∃ (L : Type) (_ : Fintype L) (A C : Matrix (Fin p.dim) L ℤ),
      Blocks h J (B^(p.dim+p.dim+1)) A C := by
  obtain ⟨L,_,Y,hY,hi,he⟩ := integer_plane hp
  rw [Fintype.card_sum,Fintype.card_fin] at hY
  let A := Matrix.of fun i k => Y (Sum.inl i) k
  let C := Matrix.of fun i k => Y (Sum.inr i) k
  refine ⟨L,inferInstance,A,C,fun i k => hY (Sum.inl i) k,fun i k => hY (Sum.inr i) k,?_,?_⟩
  · intro x y hx hy
    apply hi
    funext i
    rcases i with i|i
    · exact congrFun hx i
    exact congrFun hy i
  intro x y
  constructor
  · intro hxy
    have hm : logPair h (x,y) ∈ Set.range (integerRows Y).mulVec := by
      rw [← he]
      exact ⟨⟨(x,y),hxy⟩,rfl⟩
    obtain ⟨v,hv⟩ := hm
    exact ⟨v,funext (fun i => congrFun hv (Sum.inl i)),funext (fun i => congrFun hv (Sum.inr i))⟩
  rintro ⟨v,hx,hy⟩
  have hm : logPair h (x,y) ∈ Set.range (fun u : ↥J => logPair h u.val) := by
    rw [he]
    refine ⟨v,?_⟩
    funext i
    rcases i with i|i
    · exact congrFun hx i
    exact congrFun hy i
  obtain ⟨⟨⟨a,c⟩,hac⟩,hu⟩ := hm
  have ha : a = x := (logarithm h).injective (funext fun i => congrFun hu (Sum.inl i))
  have hc : c = y := (logarithm h).injective (funext fun i => congrFun hu (Sum.inr i))
  rwa [← ha,← hc]

namespace Blocks

variable {A C : Matrix (Fin p.dim) L ℤ}

theorem left_onto (hB : Blocks h J B A C) (hl : OntoLeft J) :
    Function.Surjective (integerRows A).mulVec := by
  intro u
  obtain ⟨x,rfl⟩ := (logarithm h).surjective u
  obtain ⟨y,hy⟩ := hl x
  obtain ⟨v,hv,_⟩ := (hB.range _ _).mp hy
  exact ⟨v,hv⟩

theorem right_onto (hB : Blocks h J B A C) (hr : OntoRight J) :
    Function.Surjective (integerRows C).mulVec := by
  intro u
  obtain ⟨y,rfl⟩ := (logarithm h).surjective u
  obtain ⟨x,hx⟩ := hr y
  obtain ⟨v,_,hv⟩ := (hB.range _ _).mp hx
  exact ⟨v,hv⟩

theorem right_injective (hB : Blocks h J B A C) (hj : ∀ i, i ≤ j)
    (hs : SingleCenter M j) (hl : OntoLeft J) (hf : Free M j J) :
    Function.Injective (integerRows C).mulVec := by
  intro u v he
  obtain ⟨x,hx⟩ := (logarithm h).surjective (integerRows A *ᵥ u)
  obtain ⟨y,hy⟩ := (logarithm h).surjective (integerRows A *ᵥ v)
  obtain ⟨z,hz⟩ := (logarithm h).surjective (integerRows C *ᵥ u)
  have h₁ := (hB.range x z).mpr ⟨u,hx.symm,hz.symm⟩
  have h₂ := (hB.range y z).mpr ⟨v,hy.symm,he.symm.trans hz.symm⟩
  exact hB.injective u v (hx.symm.trans
    ((congrArg (logarithm h) (hf.unique h hj hs hl h₁ h₂)).trans hy)) he

theorem reorder (hB : Blocks h J B A C) (σ : L ≃ Fin p.dim) :
    Blocks h J B (A.submatrix id σ.symm) (C.submatrix id σ.symm) := by
  have he (X : Matrix (Fin p.dim) L ℤ) (x : (Fin p.dim) → ℝ) :
      integerRows (X.submatrix id σ.symm) *ᵥ x = integerRows X *ᵥ (x ∘ σ) := by
    funext i
    change (∑ j, (X i (σ.symm j):ℝ)*x j) = ∑ k, (X i k:ℝ)*x (σ k)
    rw [← Equiv.sum_comp σ (fun j => (X i (σ.symm j):ℝ)*x j)]
    simp only [Equiv.symm_apply_apply]
  refine ⟨fun i k => hB.left i _,fun i k => hB.right i _,?_,?_⟩
  · intro x y hx hy
    rw [he,he] at hx hy
    exact funext fun i => by simpa using congrFun (hB.injective _ _ hx hy) (σ.symm i)
  intro x y
  rw [hB.range]
  constructor
  · rintro ⟨v,hv,hv'⟩
    refine ⟨v ∘ σ.symm,?_⟩
    rw [he,he,Function.comp_assoc,Equiv.symm_comp_self,Function.comp_id]
    exact ⟨hv,hv'⟩
  rintro ⟨v,hv,hv'⟩
  rw [he] at hv hv'
  exact ⟨_,hv,hv'⟩

end Blocks

theorem RationalPlane.square (hp : RationalPlane h J B) (hj : ∀ i, i ≤ j)
    (hs : SingleCenter M j) (hl : OntoLeft J) (hr : OntoRight J) (hf : Free M j J) :
    ∃ A C : Matrix (Fin p.dim) (Fin p.dim) ℤ, Blocks h J (B^(p.dim+p.dim+1)) A C := by
  obtain ⟨L,_,A,C,hB⟩ := hp.blocks
  let E := LinearEquiv.ofBijective (integerRows C).mulVecLin
    ⟨hB.right_injective hj hs hl hf,hB.right_onto hr⟩
  let σ : L ≃ (Fin p.dim) := Fintype.equivOfCardEq (by simpa only [Module.finrank_pi] using E.finrank_eq)
  exact ⟨_,_,hB.reorder σ⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
