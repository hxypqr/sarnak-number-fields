module

public import Mathlib

/-!
# The normalized filter for a prescribed class

The index set of the sum may be infinite. Separate summability of
the finitely many twists suffices. The error bound is unchanged by
averaging, including when the wanted class is not the identity.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open scoped Classical

abbrev ClassDual (G : Type) [CommGroup G] := AddChar (Additive G) ℂ

variable {G I : Type} [CommGroup G] [Fintype G]

def classMean (c : G) (F : ClassDual G → ℂ) : ℂ :=
  (∑ ψ : ClassDual G, F ψ * ψ (-Additive.ofMul c)) / (Fintype.card G : ℂ)

theorem classMean_apply (c x : G) (z : ℂ) :
    classMean c (fun ψ => z * ψ (Additive.ofMul x)) = if x = c then z else 0 := by
  have hc : Fintype.card (Additive G) = Fintype.card G :=
    Fintype.card_congr (show Additive G ≃ G from Equiv.refl G)
  have hn : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have he : Additive.ofMul x + -Additive.ofMul c = 0 ↔ x = c := by
    rw [← sub_eq_add_neg, sub_eq_zero]
    rfl
  unfold classMean
  simp_rw [mul_assoc, ← AddChar.map_add_eq_mul]
  rw [← Finset.mul_sum, AddChar.sum_apply_eq_ite, hc]
  by_cases h : x = c
  · rw [ite_eq_left (he.mpr h), ite_eq_left h, mul_div_cancel_right₀ _ hn]
  · rw [ite_eq_right (mt he.mp h), ite_eq_right h, mul_zero, zero_div]

theorem classMean_error (c : G) (F M : ClassDual G → ℂ) {E : ℝ}
    (h : ∀ ψ, ‖F ψ - M ψ‖ ≤ E) :
    ‖classMean c F - classMean c M‖ ≤ E := by
  have hc : Fintype.card (ClassDual G) = Fintype.card G :=
    (show Fintype.card (ClassDual G) = Fintype.card (Additive G) from AddChar.card_eq).trans
      (Fintype.card_congr (show Additive G ≃ G from Equiv.refl G))
  have hn : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  unfold classMean
  rw [← sub_div, ← Finset.sum_sub_distrib, norm_div, Complex.norm_natCast, div_le_iff₀ hn]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ψ : ClassDual G, E := Finset.sum_le_sum fun ψ _ => by
      rw [← sub_mul, norm_mul, ψ.norm_apply, mul_one]
      exact h ψ
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul, mul_comm]

theorem classMean_hasSum (c : G) (g : I → G) (w : I → ℂ)
    (F : ClassDual G → I → ℂ) (S : ClassDual G → ℂ)
    (hf : ∀ ψ i, F ψ i = w i * ψ (Additive.ofMul (g i)))
    (hs : ∀ ψ, HasSum (F ψ) (S ψ)) :
    HasSum (fun i => if g i = c then w i else 0) (classMean c S) := by
  have ht := hasSum_sum (s := Finset.univ)
    (f := fun ψ i => F ψ i * ψ (-Additive.ofMul c))
    (a := fun ψ => S ψ * ψ (-Additive.ofMul c))
    (fun ψ _ => (hs ψ).mul_right _)
  refine (ht.div_const (Fintype.card G : ℂ)).congr_fun ?_
  intro i
  change (if g i = c then w i else 0) = classMean c (fun ψ => F ψ i)
  simp_rw [hf]
  exact (classMean_apply c (g i) (w i)).symm

end SarnakK.Hecke
