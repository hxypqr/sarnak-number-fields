module

public import SarnakK.RaisingBridgeHorizontalForm

/-!
# Triangular increments of a graded coordinate law

If one input has no coordinates strictly before the current one, the
current coordinate adds. This elementary property passes to ordered
subsets of the coordinates on a horizontal kernel.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Malcev MvPolynomial
open scoped Classical

structure ChainLaw {G : Type} [Group G] {r : ℕ} (X : G ≃ Space r) : Prop where
  zero : X 1 = 0
  add : ∀ x y : G, ∀ i,
    ((∀ j, j < i → X x j = 0) ∨ (∀ j, j < i → X y j = 0)) →
    X (x*y) i = X x i + X y i

theorem NilSize.chain {p : Presentation} {M : Realization p} {s D : ℕ}
    (h : NilSize M s D) : ChainLaw M.law.coord := by
  refine ⟨h.identity,?_⟩
  intro x y i he
  let X := M.law.coord
  let w := Sum.elim M.law.weight M.law.weight
  let a := Sum.elim (X x) (0 : Space p.dim)
  let b := Sum.elim (0 : Space p.dim) (X y)
  let f (z : Fin p.dim ⊕ Fin p.dim → ℝ) := (M.law.mulPoly i).eval₂ (algebraMap ℚ ℝ) z
  have h₀ : X 1 = 0 := h.identity
  have hz : f 0 = 0 := by
    have ht := M.law.mulLaw 1 1 i
    have hu : Sum.elim (X 1) (X 1) = (0 : Fin p.dim ⊕ Fin p.dim → ℝ) := by
      funext j; cases j <;> simp [h₀]
    change X (1*1) i = f (Sum.elim (X 1) (X 1)) at ht
    rw [hu,one_mul,h₀,Pi.zero_apply] at ht
    exact ht.symm
  have ha : f a = X x i := by
    have ht := M.law.mulLaw x 1 i
    rw [h.identity,mul_one] at ht
    exact ht.symm
  have hb : f b = X y i := by
    have ht := M.law.mulLaw 1 y i
    rw [h.identity,one_mul] at ht
    exact ht.symm
  have hab : a+b = Sum.elim (X x) (X y) := by
    funext j; cases j <;> simp [a,b]
  have hw : ∀ j, 0 < w j := by rintro (j|j) <;> exact M.law.positive j
  have hs : f (a+b) + f 0 = f a + f b := by
    rcases he with hx|hy
    · rw [add_comm a b,add_comm (f a)]
      apply eval_split hw (M.law.mulDegree i)
      rintro (j|j) hj
      · exact ⟨h.sorted (le_of_not_gt fun hj' => hj (hx j hj')),rfl⟩
      exact (hj rfl).elim
    apply eval_split hw (M.law.mulDegree i)
    rintro (j|j) hj
    · exact (hj rfl).elim
    exact ⟨h.sorted (le_of_not_gt fun hj' => hj (hy j hj')),rfl⟩
  rw [hab,hz,add_zero,ha,hb] at hs
  rw [M.law.mulLaw]
  exact hs

namespace ChainLaw

variable {G : Type} [Group G] {r : ℕ} {X : G ≃ Space r} (h : ChainLaw X)

include h

theorem tail {x y : G} {i : Fin r} (he : ∀ j, j < i → X x j = X y j) :
    ∀ j, j < i → X (x*y⁻¹) j = 0 := by
  suffices ht : ∀ k, ∀ j : Fin r, j.val = k → j < i → X (x*y⁻¹) j = 0 from
    fun j hj => ht _ j rfl hj
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j hj hi
    subst k
    have hw := h.add (x*y⁻¹) y j (.inl fun l hl => ih _ hl l rfl (hl.trans hi))
    rw [inv_mul_cancel_right,he _ hi] at hw
    linarith

theorem head {x y : G} {i : Fin r} (he : ∀ j, j < i → X x j = X y j) :
    ∀ j, j < i → X (x⁻¹*y) j = 0 := by
  suffices ht : ∀ k, ∀ j : Fin r, j.val = k → j < i → X (x⁻¹*y) j = 0 from
    fun j hj => ht _ j rfl hj
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro j hj hi
    subst k
    have hw := h.add x (x⁻¹*y) j (.inr fun l hl => ih _ hl l rfl (hl.trans hi))
    rw [mul_inv_cancel_left,he _ hi] at hw
    linarith

theorem product {x y a b : G} (i : Fin r)
    (hx : ∀ j, j < i → X x j = X a j) (hy : ∀ j, j < i → X y j = X b j) :
    X (x*y) i = X (a*b) i + (X x i-X a i) + (X y i-X b i) := by
  have h₁ := h.tail hx
  have h₂ := h.head (x := b) (y := y) (i := i) (fun j hj => (hy j hj).symm)
  have ha := h.add (x*a⁻¹) a i (.inl h₁)
  have hb := h.add b (b⁻¹*y) i (.inr h₂)
  rw [inv_mul_cancel_right] at ha
  rw [mul_inv_cancel_left] at hb
  have ht := h.add ((x*a⁻¹)*(a*b)) (b⁻¹*y) i (.inr h₂)
  rw [h.add (x*a⁻¹) (a*b) i (.inl h₁),show x*a⁻¹*(a*b)*(b⁻¹*y) = x*y by group] at ht
  linarith

theorem inverse {x a : G} (i : Fin r) (hx : ∀ j, j < i → X x j = X a j) :
    X (x⁻¹) i = X (a⁻¹) i - (X x i-X a i) := by
  have h₁ := h.tail hx
  have ha := h.add (x*a⁻¹) a i (.inl h₁)
  have hb := h.add x⁻¹ (x*a⁻¹) i (.inr h₁)
  rw [inv_mul_cancel_right] at ha
  rw [inv_mul_cancel_left] at hb
  linarith

end ChainLaw
end SarnakK.PrimeTransfer
