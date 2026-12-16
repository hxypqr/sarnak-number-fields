module

public import SarnakK.PlaneKBracketBits
public import SarnakK.RealizeKGraphPrune

/-!
# Cutting vertical obstructions for arbitrary separated targets
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Bracket

variable {G F : Type} [AddCommGroup G] [AddCommGroup F]
  {k m n d M N : ℕ}

set_option maxHeartbeats 800000 in
theorem halve (hs : Separates F) (S : Finset F) (hS : ∀ x ∈ S, x ≠ 0) :
    ∃ χ : Test F, 2*(S.filter (near χ)).card ≤ S.card := by
  choose θ hθ using fun x : S => hs.far (hS _ x.property)
  let score (b : S → Bool) := ∑ x ∈ S, if near (selector θ b) x then (1:ℕ) else 0
  have h (x : F) (hx : x ∈ S) :
      2 * (∑ b : S → Bool, if near (selector θ b) x then 1 else 0) ≤
        Fintype.card (S → Bool) := near_count θ ⟨x,hx⟩ (hθ ⟨x,hx⟩)
  have hh := Finset.sum_le_sum (s := S) h
  rw [← Finset.mul_sum,Finset.sum_comm,Finset.sum_const,smul_eq_mul] at hh
  have hh' : 2 * (∑ b, score b) ≤ S.card * Fintype.card (S → Bool) := by
    exact hh
  obtain ⟨b,_,hb⟩ := Finset.exists_min_image Finset.univ score Finset.univ_nonempty
  have hm := Finset.sum_le_sum hb
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at hm
  refine ⟨selector θ b,Nat.le_of_mul_le_mul_right ?_ (Fintype.card_pos (α := S → Bool))⟩
  rw [Finset.card_filter]
  change 2 * score b * Fintype.card (S → Bool) ≤ _
  rw [mul_assoc,mul_comm (score b)]
  exact (Nat.mul_le_mul_left _ hm).trans hh'

omit [AddCommGroup G] in
theorem cluster {V : Finset ℂ} (hv : CircleCover (8*m) V) (A : Finset G)
    (f : G → F) (χ : Test F) :
    ∃ B ⊆ A, A.card ≤ V.card * B.card ∧ ∀ x ∈ B, ∀ y ∈ B,
      ‖val (χ (f x)) - val (χ (f y))‖ ≤ 1/(16*m:ℝ) := by
  let u (x : G) := val (χ (f x))
  let r : ℝ := 1/(4*((8*m:ℕ):ℝ))
  let cell (a : ℂ) := A.filter fun x => ‖u x-a‖ ≤ r
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image V (fun a => (cell a).card) hv.1
  refine ⟨cell a,Finset.filter_subset _ _,?_,fun x hx y hy => ?_⟩
  · have hsub : A ⊆ V.biUnion cell := by
      intro x hx
      obtain ⟨b,hb,h⟩ := hv.2 (u x) (val_norm _)
      exact Finset.mem_biUnion.mpr ⟨b,hb,Finset.mem_filter.mpr ⟨hx,h⟩⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum hmax).trans (by simp)))
  have hh := norm_sub_le_norm_sub_add_norm_sub (u x) a (u y)
  rw [norm_sub_rev a] at hh
  refine hh.trans ((add_le_add (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2).trans ?_)
  unfold r
  push_cast
  exact le_of_eq (by ring)

end SarnakK.Hecke.CoordinateInverse.Derivative.Bracket
