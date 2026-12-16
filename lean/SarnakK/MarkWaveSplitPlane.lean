module

public import SarnakK.MarkWavePlane
public import SarnakK.MarkWaveFilteredFormula
public import SarnakK.MarkWaveOrderedLaw

/-!
# Ordered base and kernel coordinates on a filtered plane
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open Matrix
open scoped Classical BigOperators

variable {I J H T : Type} [Fintype I] [Fintype J] {b s : ℕ}

theorem split_order [Fintype T] (w : T → ℕ) (t : Finset T) :
    ∃ a r : ℕ, ∃ σ : (Fin a ⊕ Fin r) ≃ T,
      (∀ i, σ (.inl i) ∈ t) ∧ (∀ j ∈ t, ∃ i, σ (.inl i) = j) ∧
      Monotone (fun j => w (σ (.inr j))) := by
  let p (i : T) := i ∈ t
  let e := Fintype.equivFin {i : T // p i}
  obtain ⟨f,hf⟩ := degree_order (fun j : {i : T // ¬ p i} => w j.val)
  let σ := (Equiv.sumCongr e.symm f.symm).trans (Equiv.sumCompl p)
  refine ⟨_,_,σ,fun i => (e.symm i).property,?_,?_⟩
  · intro j hj
    refine ⟨e ⟨j,hj⟩,?_⟩
    change (e.symm (e ⟨j,hj⟩)).val = j
    rw [Equiv.symm_apply_apply]
  intro i j hij
  exact hf (f.symm i) (f.symm j) (by simpa using hij)

structure SplitPlane (x : H → I ⊕ J → ℝ) (w : I ⊕ J → ℕ) (s b : ℕ) where
  a : ℕ
  r : ℕ
  dim : Fintype.card (Fin a ⊕ Fin r) ≤ Fintype.card (I ⊕ J)
  Y : H ≃ (Fin a ⊕ Fin r → ℝ)
  grade : Fin a ⊕ Fin r → ℕ
  inherited : ∀ j, ∃ i, grade j = w i
  order : Monotone (fun j => grade (.inr j))
  forward : FilteredFormula s b grade w Y x
  backward : FilteredFormula s b w grade x Y
  base : ∀ h g, (∀ i, Y h (.inl i) = Y g (.inl i)) → x h ∘ Sum.inl = x g ∘ Sum.inl
  read : FormulaOn 1 b (fun h => x h ∘ Sum.inl) (fun h i => Y h (.inl i))
  origin : ∀ h, x h = 0 → Y h = 0

namespace AdaptedPlane

variable {x : H → I ⊕ J → ℝ} {w : I ⊕ J → ℕ} (C : AdaptedPlane x w b)

theorem dim : Fintype.card C.T ≤ Fintype.card (I ⊕ J) := by
  have hi : Function.Injective (realRows C.P).mulVec := by
    intro y z
    obtain ⟨m,rfl⟩ := C.Y.surjective y
    obtain ⟨n,rfl⟩ := C.Y.surjective z
    intro he
    rw [C.forward,C.forward] at he
    rw [← C.backward,← C.backward,he]
  simpa only [Module.finrank_pi] using
    (Matrix.mulVec_injective_iff.mp hi).fintype_card_le_finrank

include C in
set_option maxHeartbeats 600000 in
theorem split (hb : 0 < b) (hs : 0 < s) : Nonempty (SplitPlane x w s b) := by
  obtain ⟨a,r,σ,ha,hr,ho⟩ := split_order C.grade C.axes
  let Y := C.Y.trans (σ.symm.arrowCongr (Equiv.refl ℝ))
  let P := C.P.submatrix id σ
  have hp : MatrixSize b P := C.psize.submatrix _ _
  have hg : GradedMatrix w (C.grade ∘ σ) P := fun i j => C.pgraded i (σ j)
  refine ⟨⟨a,r,(Fintype.card_congr σ).le.trans C.dim,Y,C.grade ∘ σ,
    fun j => C.inherited (σ j),ho,?_,?_,?_,?_,?_⟩⟩
  · intro i
    refine ⟨_,rowPoly_size hp hb hs i,rowPoly_weight hg i,fun h => ?_⟩
    rw [rowPoly_eval,← C.forward h]
    exact (Equiv.sum_comp σ (fun j => (C.P i j:ℝ)*C.Y h j)).symm
  · intro j
    refine ⟨_,rowPoly_size C.rsize hb hs (σ j),rowPoly_weight C.rgraded (σ j),fun h => ?_⟩
    rw [rowPoly_eval,C.backward]
    rfl
  · intro h g he
    apply C.base
    intro i hi
    obtain ⟨j,rfl⟩ := hr i hi
    exact he j
  · intro i
    let j : ↥C.axes := ⟨σ (.inl i),ha i⟩
    refine ⟨_,rowPoly_size C.vsize hb (by decide : 0 < 1) j,fun h => ?_⟩
    rw [rowPoly_eval]
    exact C.read h j
  intro h hh
  funext j
  change C.Y h (σ j) = 0
  rw [← C.backward,hh,Matrix.mulVec_zero,Pi.zero_apply]

end AdaptedPlane
end SarnakK.PrimeTransfer.MarkWave
