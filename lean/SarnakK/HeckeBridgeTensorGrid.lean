module

public import SarnakK.HeckeBridgeGridBounds
public import SarnakK.HeckeBridgeRealPolynomials

/-!
# Successive interpolation from a positive rectangular tensor grid
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

variable {I : Type} [Fintype I] {L : ℕ} {R B : ℝ} {f : (I → ℝ) → ℝ}

def Nodes (d L : ℕ) (x : ℝ) := ∃ i ≤ d, x = node (stride d L) i

def Sampled (d L : ℕ) (B : ℝ) (f : (I → ℝ) → ℝ) :=
  ∀ x, (∀ i, Nodes d L (x i)) → |f x| ≤ B

def boxCost (d n : ℕ) (R : ℝ) := (growth d R)^n

omit [Fintype I] in
theorem partial_box (h : OnLines d f) (hl : d+1 ≤ L) (hr : 0 ≤ R)
    (hb : Sampled d L B f) (s : Finset I) (x : I → ℝ)
    (hx : ∀ i ∈ s, |x i| ≤ R*L) (hg : ∀ i ∉ s, Nodes d L (x i)) :
    |f x| ≤ boxCost d s.card R * B := by
  induction s using Finset.induction_on generalizing x with
  | empty => simpa [boxCost] using hb x (fun i => hg i (by simp))
  | @insert i s hi ih =>
    let b := Function.update x i 0
    let v : I → ℝ := Pi.single i 1
    have he (t : ℝ) : b+t•v = Function.update x i t := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [b,v]
      simp [b,v,Pi.single_eq_of_ne hj,Function.update_of_ne hj]
    obtain ⟨P,hP,hP'⟩ := h b v
    have hu : P.eval (x i) = f x := by rw [← hP',he,Function.update_eq_self]
    rw [← hu,Finset.card_insert_of_notMem hi,boxCost,pow_succ',mul_assoc]
    refine grid_bound hP hl hr ?_ (hx i (Finset.mem_insert_self _ _))
    intro j hj
    rw [← hP',he]
    refine ih _ ?_ ?_
    · intro k hk
      rw [Function.update_of_ne (show k ≠ i from fun h' => hi (h' ▸ hk))]
      exact hx _ (Finset.mem_insert_of_mem hk)
    intro k hk
    by_cases he' : k = i
    · subst k
      rw [Function.update_self]
      exact ⟨j,hj,rfl⟩
    rw [Function.update_of_ne he']
    exact hg _ (by simp [he',hk])

theorem box_bound (h : OnLines d f) (hl : d+1 ≤ L) (hr : 0 ≤ R)
    (hb : Sampled d L B f) {x : I → ℝ} (hx : ‖x‖ ≤ R*L) :
    |f x| ≤ boxCost d (Fintype.card I) R * B := by
  apply partial_box h hl hr hb Finset.univ
  · intro i _
    exact (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x i).trans hx)
  simp

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
