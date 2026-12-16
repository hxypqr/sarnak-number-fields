module

public import SarnakK.MarkWaveSquareZero

/-!
# Coordinate systems for a given rational plane

Restriction to the pivot rows is an isomorphism. The dual change
replaces selected coordinates by functions of the projection, so the
remaining ones give coordinates on each fibre.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open Matrix
open scoped Classical BigOperators

variable {I J H : Type} [Fintype J] {b : ℕ}

namespace ColumnBasis

variable {A : Matrix I J ℚ} {w : I → ℕ} (C : ColumnBasis A w b) {x : H → I → ℝ}

def coordinates (hx : Function.Injective x) (hr : Set.range x = Set.range (realRows A).mulVec) :
    H ≃ (↥C.axes → ℝ) := by
  let f (h : H) (i : ↥C.axes) := x h i.val
  have hf (h) : realRows C.P *ᵥ f h = x h := by
    obtain ⟨v,hv⟩ : ∃ v, realRows A *ᵥ v = x h := by
      change x h ∈ Set.range (realRows A).mulVec
      rw [← hr]; exact ⟨h,rfl⟩
    unfold f
    rw [← hv]
    exact C.recover v
  refine Equiv.ofBijective f ⟨fun y z hyz => hx (by rw [← hf y,hyz,hf]),?_⟩
  intro v
  have hm : realRows C.P *ᵥ v ∈ Set.range x := by
    rw [hr,C.read]
    exact ⟨_,rfl⟩
  obtain ⟨h,hh⟩ := hm
  refine ⟨h,funext fun j => ?_⟩
  unfold f
  rw [hh]
  exact C.pivot v j

theorem coordinates_apply (hx : Function.Injective x)
    (hr : Set.range x = Set.range (realRows A).mulVec) (h) (i : ↥C.axes) :
    C.coordinates hx hr h i = x h i.val := rfl

theorem coordinates_eval (hx : Function.Injective x)
    (hr : Set.range x = Set.range (realRows A).mulVec) (h) :
    realRows C.P *ᵥ C.coordinates hx hr h = x h := by
  obtain ⟨v,hv⟩ : ∃ v, realRows A *ᵥ v = x h := by
    change x h ∈ Set.range (realRows A).mulVec
    rw [← hr]; exact ⟨h,rfl⟩
  change realRows C.P *ᵥ (fun i => x h i.val) = x h
  rw [← hv]
  exact C.recover v

end ColumnBasis

namespace DualRows

variable [DecidableEq J] {w : J → ℕ} {Q : Matrix I J ℚ} (C : DualRows Q w b)

def adapt : (J → ℝ) ≃ (J → ℝ) where
  toFun x := realRows (1+C.extra) *ᵥ x
  invFun y := realRows (1-C.extra) *ᵥ y
  left_inv x := by simp only [mulVec_mulVec,← realRows_mul,C.dec_inc,realRows_one,one_mulVec]
  right_inv y := by simp only [mulVec_mulVec,← realRows_mul,C.inc_dec,realRows_one,one_mulVec]

theorem adapt_read (x : J → ℝ) (i : ↥C.axes) :
    C.adapt x i.val = (realRows C.Pᵀ *ᵥ x) i := by
  change (realRows (1+C.extra) i.val) ⬝ᵥ x = (realRows C.Pᵀ i) ⬝ᵥ x
  rw [show realRows (1+C.extra) i.val = realRows C.Pᵀ i by
    funext j; rw [realRows_apply,C.row]; rfl]

theorem adapt_base (x y : J → ℝ) (h : ∀ i ∈ C.axes, C.adapt x i = C.adapt y i) :
    realRows Q *ᵥ x = realRows Q *ᵥ y := by
  apply C.determine
  funext i
  rw [← C.adapt_read,← C.adapt_read]
  exact h _ i.property

end DualRows
end SarnakK.PrimeTransfer.MarkWave
