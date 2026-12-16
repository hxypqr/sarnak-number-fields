module

public import SarnakK.HeckeBridgeRelativeComponents

/-!
# Reassembling a target polynomial from independent homogeneous solutions
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Transport
open Interpolation Malcev Hecke OrdinaryLaw
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {s i h j N W q T C B Y u : ℕ} {ρ : ℝ} {P : Finset (𝓞 K)}
    {A : Type} [AddCommGroup A]

variable {I : Type} {D : ℕ → Type} [Fintype I] [∀ j, Fintype (D j)]

variable {J : Type} [Fintype J] {w : I → ℕ} {v : J → ℕ} {m : ℕ}
    {Z : Matrix I J ℚ} {L : SplitFrame I D} {x : Fields e s I} {y : Fields e s J}

namespace QuotientFrame

theorem recover (h : QuotientFrame w v Z m L) (hx : Fields.Graded x w) (hv : ∀ a, v a ≤ s)
    (hz : ∀ i, w i < m → ∀ t, x.val t i = 0) (hr : L.records e s x = 0) :
    ∃ y : Fields e s J, Fields.Graded y v ∧
      ∀ t i, w i ≤ m → evaluateMatrix Z (y.val t) i = x.val t i := by
  choose f hf he using h.solve_all hx hz hr
  let u (l) (t : 𝓞 K) := f l (Fields.extract e s l I x t)
  let Y (t : 𝓞 K) := ∑ l ∈ Finset.range (s+1), u l t
  have H (a : J) (l) : (Terms.monomials e (v a)).Spans (fun t => u l t a) := by
    rcases le_or_gt l (v a) with hl|hl
    · exact (Form.linear (f l) (Fields.form x l) a).1.raise hl
    have h' : (fun t => u l t a) = 0 := funext fun t => hf l _ a hl
    rw [h']
    exact Terms.monomial_constant e _ 0
  have hY (a : J) : (Terms.monomials e (v a)).Spans (fun t => Y t a) := by
    simp only [Y,Finset.sum_apply]
    exact Terms.Spans.sums _ (fun l _ => H a l)
  refine ⟨⟨Y,fun a => (hY a).raise (hv a)⟩,hY,?_⟩
  intro t i hi
  change evaluateMatrix Z (Y t) i = x.val t i
  have h₁ := congrArg (fun g : 𝓞 K → I → ℝ => g t i) (Fields.sum x)
  simp only [Finset.sum_apply] at h₁
  rw [← h₁]
  simp only [evaluateMatrix,Y,Finset.sum_apply,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => he l t i hi

theorem realize_high (h : QuotientFrame w v Z m L) (z : Rows e s D) (i : I)
    (hi : w i ≠ m) (t) : (L.realize e s z).val t i = 0 := by
  change (∑ l ∈ Finset.range (s+1), L.write l (z.val l t)) i = _
  simp only [Finset.sum_apply,h.support _ _ _ hi,Finset.sum_const_zero]

theorem realize_graded (h : QuotientFrame w v Z m L) (z : Rows e s D) :
    Fields.Graded (L.realize e s z) w := by
  intro i
  by_cases hi : w i = m
  · change (Terms.monomials e (w i)).Spans
      (fun t => (∑ l ∈ Finset.range (s+1), L.write l (z.val l t)) i)
    simp only [Finset.sum_apply]
    apply Terms.Spans.sums
    intro l _
    rcases le_or_gt l m with hl|hl
    · exact (L.piece z l i).1.raise (hl.trans_eq hi.symm)
    simp only [h.tail _ hl,Pi.zero_apply]
    exact Terms.monomial_constant e _ 0
  simp only [h.realize_high z i hi]
  exact Terms.monomial_constant e _ 0

end QuotientFrame
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
