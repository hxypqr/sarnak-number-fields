module

public import SarnakK.CornerFamily

/-!
# A bounded lookup table from a collision bound
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.DifferenceLaw
open Finset Filter
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] {n : ℕ}

theorem CornerTable.of_match {m : ℕ} {δ : ℝ} {g : G → ℂ} (hg : UnitTest g)
    (π : G → Fin m)
    (h : ∀ x y : G, ∀ a b : List G, a.length = n → b.length = n →
      faceColours π n a x = faceColours π n b y → ‖g x - g y‖ ≤ δ) :
    CornerTable g n m δ := by
  let D (v : BitFace n → Fin m) := ∃ x : G, ∃ a : List G,
    a.length = n ∧ faceColours π n a x = v
  let φ (v : BitFace n → Fin m) := if hv : D v then g hv.choose else 0
  refine ⟨π,φ,?_,?_⟩
  · intro v
    unfold φ
    split
    · exact hg _
    · simp
  intro x a ha
  have hx : D (faceColours π n a x) := ⟨x,a,ha,rfl⟩
  unfold φ
  rw [dite_eq_left hx]
  obtain ⟨b,hb,he⟩ := hx.choose_spec
  exact h x hx.choose a b ha hb he.symm

theorem CornerTable.raise {m M : ℕ} {g : G → ℂ} {δ : ℝ}
    (h : CornerTable g n m δ) (hle : m ≤ M) : CornerTable g n M δ := by
  obtain ⟨π,v,hv,ha⟩ := h
  let e := Fin.castLEEmb hle
  let _ : Nonempty (Fin m) := ⟨π 0⟩
  let p := Function.invFun e
  have hp := Function.leftInverse_invFun e.injective
  refine ⟨e ∘ π,fun w => v (p ∘ w),fun _ => hv _,?_⟩
  intro x t ht
  have hw : p ∘ faceColours (e ∘ π) n t x = faceColours π n t x := by
    funext b
    exact hp _
  change ‖g x - v (p ∘ faceColours (e ∘ π) n t x)‖ ≤ δ
  rw [hw]
  exact ha x t ht

end SarnakK.DifferenceLaw
