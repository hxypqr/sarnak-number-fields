module

public import SarnakK.DetectKDirection

/-! # Polynomial corrections and descent to a character kernel -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}

namespace Direction

variable {U : Slice A} (D : Direction U k d B)


def move (x : ℝ) := A.flow D.point (x/pairing k D.a)

theorem move_zero : D.move 0 = 1 := by rw [move,zero_div,A.flow_zero]

theorem move_member (x : ℝ) : D.move x ∈ U.H := D.flow_member _

theorem move_eval (x : ℝ) : χ A k (D.move x) = x := by
  rw [move,D.eval,mul_div_cancel₀ _ (Int.cast_ne_zero.mpr D.active)]

theorem move_add (x y : ℝ) : D.move (x+y) = D.move x * D.move y := by
  rw [move,move,move,add_div,A.flow_add]

theorem move_neg (x : ℝ) : D.move (-x) = (D.move x)⁻¹ := by
  rw [move,move,neg_div,A.flow_neg]

theorem move_sub (x y : ℝ) : D.move (x-y) = D.move x * (D.move y)⁻¹ := by
  rw [sub_eq_add_neg,D.move_add,D.move_neg]

theorem move_polynomial {u : 𝓞 K → ℝ} (hu : (Terms.monomials e d).Spans u) :
    A.GroupPolynomial (D.move ∘ u) := by
  have hh (l : List (𝓞 K)) : ∃ v, DegreeDrop e d l.length v ∧
      X.iterate (D.move ∘ u) l = D.move ∘ v := by
    induction l with
    | nil => exact ⟨u,⟨hu,fun h => (Nat.not_lt_zero _ h).elim⟩,rfl⟩
    | cons a l ih =>
      obtain ⟨v,hv,he⟩ := ih
      refine ⟨_,hv.next a,?_⟩
      funext t
      rw [iterate,he,PolynomialSpace.diff]
      exact (D.move_sub _ _).symm
  intro l t
  obtain ⟨v,hv,he⟩ := hh l
  rw [he,Function.comp_apply]
  rcases le_or_gt l.length d with hl|hl
  · exact A.descending hl (D.flow_weight _)
  rw [hv.vanish hl,D.move_zero]
  exact Subgroup.one_mem _

theorem move_path {u : 𝓞 K → ℝ} (hu : (Terms.monomials e d).Spans u) :
    D.move ∘ u ∈ X.paths := (A.group_polynomial_iff _).mp (D.move_polynomial hu)

theorem correction (hk : U.Character k) {x : X.G} (hx : x ∈ U.H)
    {u v : ℝ} (he : χ A k x = u+v) :
    (D.move u)⁻¹ * x * (D.move v)⁻¹ ∈ hk.next.H := by
  rw [← D.move_neg,← D.move_neg]
  have h := U.H.mul_mem (D.move_member (-u)) hx
  refine ⟨U.H.mul_mem h (D.move_member _),?_⟩
  rw [hk.add _ h _ (D.move_member _),hk.add _ (D.move_member _) x hx,D.move_eval,D.move_eval,he]
  ring

end Direction
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
