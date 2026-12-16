module

public import SarnakK.MarkWaveSplitPlane

/-!
# Rational height of a plane from a spanning family

No independence or size bound on the input spanning family is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Submodule Matrix
open scoped Classical BigOperators

variable {I J H : Type} {b s : ℕ}

def PlaneHeight (b : ℕ) (V : Set (I → ℝ)) : Prop :=
  ∃ S : Set (I → ℝ), V = (span ℝ S : Set (I → ℝ)) ∧
    ∀ v ∈ S, ∀ i, ∃ q : ℚ, q.num.natAbs ≤ b ∧ q.den ≤ b ∧ v i = q

namespace PlaneHeight

theorem mono {V : Set (I → ℝ)} {c : ℕ} (h : PlaneHeight b V) (hb : b ≤ c) :
    PlaneHeight c V := by
  obtain ⟨S,hS,hs⟩ := h
  refine ⟨S,hS,fun v hv i => ?_⟩
  obtain ⟨q,hn,hd,he⟩ := hs v hv i
  exact ⟨q,hn.trans hb,hd.trans hb,he⟩

theorem basis [Fintype I] {V : Set (I → ℝ)} (h : PlaneHeight b V) :
    ∃ (L : Type) (_ : Fintype L) (A : Matrix I L ℚ), MatrixSize b A ∧
      Function.Injective (realRows A).mulVec ∧ V = Set.range (realRows A).mulVec := by
  obtain ⟨S,hS,hs⟩ := h
  let h₀ := linearIndepOn_empty ℝ (id : (I → ℝ) → I → ℝ)
  let t := h₀.extend (Set.empty_subset S)
  have ht : t ⊆ S := h₀.extend_subset _
  have hi : LinearIndependent ℝ (fun v : ↥t => v.val) :=
    (h₀.linearIndepOn_extend (Set.empty_subset S)).linearIndependent
  let _ : Fintype ↥t := @Fintype.ofFinite _ hi.finite
  choose q hn hd he using fun v : ↥t => hs v.val (ht v.property)
  let A : Matrix I ↥t ℚ := Matrix.of fun i v => q v i
  have ha : (realRows A).col = (fun v : ↥t => v.val) :=
    funext fun v => funext fun i => (he v i).symm
  have hr : Set.range (realRows A).col = t := by
    rw [ha]
    ext x
    exact ⟨by rintro ⟨v,rfl⟩; exact v.property,fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  refine ⟨↥t,inferInstance,A,fun i v => ⟨hn v i,hd v i⟩,?_,?_⟩
  · rw [Matrix.mulVec_injective_iff,ha]
    exact hi
  change V = Set.range (realRows A).mulVecLin
  rw [← LinearMap.coe_range,Matrix.range_mulVecLin,hr,hS,h₀.span_extend_eq_span (Set.empty_subset S)]

theorem split [Fintype I] [Fintype J] (w : I ⊕ J → ℕ) {x : H → I ⊕ J → ℝ}
    (h : PlaneHeight b (Set.range x)) (hi : Fintype.card (I ⊕ J) ≤ b)
    (hb : 0 < b) (hs : 0 < s) (hx : Function.Injective x) :
    Nonempty (SplitPlane x w s (planeCost b)) := by
  obtain ⟨L,_,A,hA,ha,hr⟩ := h.basis
  obtain ⟨C⟩ := adapted_plane w hA hi ha hx hr
  exact C.split (hb.trans_le (le_planeCost _)) hs

end PlaneHeight
end SarnakK.PrimeTransfer.MarkWave
