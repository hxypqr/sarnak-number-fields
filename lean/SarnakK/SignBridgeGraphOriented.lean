module

public import SarnakK.SignBridgeGraphFibre

/-!
# Directed bipartitions by fixing the two bits on every non-loop
-/

@[expose] public section
noncomputable section
namespace SarnakK.Overlap
open scoped BigOperators ComplexConjugate Classical

variable {α ι : Type*} [Fintype ι]

theorem oriented_bits {x y : ι} (h : x ≠ y) :
    Fintype.card (ι → Bool) ≤ 4 *
      (Finset.univ.filter fun f : ι → Bool => f x = true ∧ f y = false).card := by
  let W := Finset.univ.filter fun f : ι → Bool => f x = true ∧ f y = false
  let g (f : ι → Bool) (z : ι) := if z = x then true else if z = y then false else f z
  have hg (f) : g f ∈ W := by simp [W,g,h.symm]
  let m (f : ι → Bool) : (Bool × Bool) × ↥W := ((f x,f y),⟨g f,hg f⟩)
  have hi : Function.Injective m := by
    intro f k he
    have hx : f x = k x := congrArg (fun z => z.1.1) he
    have hy : f y = k y := congrArg (fun z => z.1.2) he
    have hz : g f = g k := congrArg (fun z => z.2.val) he
    funext z
    by_cases hzx : z = x
    · exact hzx.symm ▸ hx
    by_cases hzy : z = y
    · exact hzy.symm ▸ hy
    simpa only [g,ite_eq_right hzx,ite_eq_right hzy] using congrFun hz z
  have hcard := Fintype.card_le_of_injective m hi
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hcard
  exact hcard

theorem oriented_cut (E : Finset α) (a b : α → ι) (hne : ∀ e ∈ E, a e ≠ b e) :
    ∃ f : ι → Bool, E.card ≤ 4 * (E.filter fun e => f (a e) = true ∧ f (b e) = false).card := by
  let p (f : ι → Bool) (e : α) := f (a e) = true ∧ f (b e) = false
  let v (f) := 4*(E.filter (p f)).card
  obtain ⟨f,_,hf⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
  refine ⟨f,le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := ι → Bool))⟩
  calc
    _ = ∑ _e ∈ E, Fintype.card (ι → Bool) := by simp [Nat.mul_comm]
    _ ≤ ∑ e ∈ E, 4*(Finset.univ.filter fun g => p g e).card :=
      Finset.sum_le_sum fun _ h => oriented_bits (hne _ h)
    _ = ∑ g, v g := by
      simp only [v,Finset.card_filter,Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ _g : ι → Bool, v f := Finset.sum_le_sum hf
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]

end SarnakK.Overlap
