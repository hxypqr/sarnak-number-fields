module

public import SarnakK.MarkWaveRecoverLaws
public import SarnakK.MarkWaveTopWeight

/-!
# Ordering rational coordinates by the recovered degrees

On every axis the group action is addition on all coordinates of
lower or equal weight. Sorting the finite coordinate set by degree
therefore supplies the triangular chart for lattice reduction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Malcev Lifting MvPolynomial
open scoped Classical BigOperators

theorem degree_order {I : Type} [Fintype I] (w : I → ℕ) :
    ∃ σ : I ≃ Fin (Fintype.card I), ∀ i j, σ i ≤ σ j → w i ≤ w j := by
  let f := Fintype.equivFin I
  let a := w ∘ f.symm
  let σ := f.trans (Tuple.sort a).symm
  refine ⟨σ,fun i j h => ?_⟩
  simpa only [σ,a,Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply,
    Equiv.symm_apply_apply] using Tuple.monotone_sort a h

namespace PolynomialSpace

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    (X : PolynomialSpace e) {s b : ℕ}
    (h : CoordinateLaws s b X.coord) (hp : ∀ i, 0 < X.degree i)

include h hp in
theorem high_add (x y : X.G) (i : X.I)
    (ha : (∀ j, X.coord x j ≠ 0 → X.degree i ≤ X.degree j) ∨
      (∀ j, X.coord y j ≠ 0 → X.degree i ≤ X.degree j)) :
    X.coord (x*y) i = X.coord x i + X.coord y i := by
  obtain ⟨p,_,hm⟩ := (h.formula i).2
  let w := Sum.elim X.degree X.degree
  have hw : ∀ j, 0 < w j := by rintro (j|j) <;> exact hp j
  let A (x y : X.G) := Sum.elim (X.coord x) (X.coord y)
  let f := fun z => p.eval₂ (algebraMap ℚ ℝ) z
  have hd := X.product_degree i hm
  have he : f (A x 1 + A 1 y) + f 0 = f (A x 1) + f (A 1 y) := by
    rcases ha with ha|ha
    · rw [add_comm (A x 1),add_comm (f (A x 1))]
      apply eval_split hw hd
      rintro (j|j) hj
      · exact ⟨ha j hj,congrFun h.zero j⟩
      exact (hj (congrFun h.zero j)).elim
    apply eval_split hw hd
    rintro (j|j) hj
    · exact (hj (congrFun h.zero j)).elim
    exact ⟨ha j hj,congrFun h.zero j⟩
  have h₀ : A 1 1 = 0 := by funext j; cases j <;> exact congrFun h.zero _
  have h₁ : A x 1 + A 1 y = A x y := by
    funext j; cases j <;> simp [A,h.zero]
  have hl (a b) : f (A a b) = X.coord (a*b) i := (hm _ _).symm
  rw [h₁,← h₀,hl,hl,hl,hl,one_mul,one_mul,mul_one,h.zero,Pi.zero_apply,add_zero] at he
  exact he

include h hp in
theorem high_axis (x : X.G) {i j : X.I} (hj : X.degree j ≤ X.degree i) (t : ℝ) :
    X.coord (x * X.coord.symm (Pi.single i t)) j =
      X.coord x j + (Pi.single i t : X.I → ℝ) j ∧
    X.coord (X.coord.symm (Pi.single i t) * x) j =
      X.coord x j + (Pi.single i t : X.I → ℝ) j := by
  have hs : ∀ l, X.coord (X.coord.symm (Pi.single i t)) l ≠ 0 → X.degree j ≤ X.degree l := by
    intro l hl
    by_cases he : l = i
    · rwa [he]
    exact (hl (by rw [Equiv.apply_symm_apply,Pi.single_eq_of_ne he])).elim
  rw [X.high_add h hp _ _ _ (.inr hs),X.high_add h hp _ _ _ (.inl hs),Equiv.apply_symm_apply,
    add_comm _ (X.coord x j)]
  exact ⟨rfl,rfl⟩

def triangular (h : CoordinateLaws s b X.coord) (hp : ∀ i, 0 < X.degree i) :
    Triangular X.coord where
  order := (degree_order X.degree).choose
  action x _ t _ hj :=
    (X.high_axis h hp x ((degree_order X.degree).choose_spec _ _ hj) t).1

end PolynomialSpace
end SarnakK.PrimeTransfer.MarkWave
