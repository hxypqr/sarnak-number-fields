module

public import SarnakK.HeckeBridgeLinearPlanes

/-!
# Annihilation of the target and liftability in a relative weight quotient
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

def Fields.Graded (x : Fields e s I) (w : I → ℕ) :=
  ∀ i, (Terms.monomials e (w i)).Spans (fun t => x.val t i)

omit [Fintype I] in
theorem Fields.Graded.truncate (hx : Fields.Graded x w) {i : I} {l : ℕ} (h : w i < l) (t) :
    Fields.extract e s l I x t i = 0 := by
  rcases le_or_gt l s with hl|hl
  · exact congrFun (part_vanish (hx i) (h.le.trans hl) h) t
  rw [Fields.vanish x hl]
  rfl

omit [Fintype I] in
theorem Fields.natural {a : I} (h : ∀ t, x.val t a = 0) (l t) :
    Fields.extract e s l I x t a = 0 := by
  change part s l (fun z => x.val z a) t = 0
  simp [part_eval,blend,h]

omit [Fintype I] in
theorem Fields.linear {Z : Matrix I J ℚ} (h : ∀ t, x.val t = evaluateMatrix Z (y.val t))
    (l t) : Fields.extract e s l I x t = evaluateMatrix Z (Fields.extract e s l J y t) := by
  funext i
  change part s l (fun z => x.val z i) t = _
  have he : (fun z => x.val z i) =
      ∑ j, (Z i j:ℝ) • (fun z => y.val z j) := by
    funext z
    simp only [h,evaluateMatrix,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [he,map_sum]
  simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

namespace QuotientFrame

theorem kills (h : QuotientFrame w v Z m L) (hy : Fields.Graded y v)
    (hx : ∀ t, x.val t = evaluateMatrix Z (y.val t)) : L.records e s x = 0 := by
  apply Subtype.ext
  funext l t
  change L.read l (Fields.extract e s l I x t) = 0
  rw [Fields.linear hx]
  exact h.target _ _ (fun _ hl => hy.truncate hl _)

theorem kills_high (h : QuotientFrame w v Z m L)
    (hx : ∀ t i, w i ≤ m → x.val t i = 0) : L.records e s x = 0 := by
  apply Subtype.ext
  funext l t
  exact h.high l (Fields.extract e s l I x t) (fun i hi =>
    Fields.natural (fun z => hx z i hi) l t)

theorem solve_all (h : QuotientFrame w v Z m L) (hx : Fields.Graded x w)
    (hz : ∀ i, w i < m → ∀ t, x.val t i = 0) (hr : L.records e s x = 0) (l : ℕ) :
    ∃ f : (I → ℝ) →ₗ[ℝ] (J → ℝ),
      (∀ y a, v a < l → f y a = 0) ∧ ∀ t i, w i ≤ m →
        evaluateMatrix Z (f (Fields.extract e s l I x t)) i = Fields.extract e s l I x t i := by
  rcases le_or_gt l m with hl|hl
  · obtain ⟨f,hf,he⟩ := h.solve l hl
    refine ⟨f,hf,fun t => he _ (fun i hi => Fields.natural (hz i hi) _ _) ?_⟩
    exact congrArg (fun y : Rows e s D => y.val l t) hr
  refine ⟨0,fun _ _ _ => rfl,?_⟩
  intro t i hi
  rw [hx.truncate (hi.trans_lt hl)]
  simp [evaluateMatrix]

end QuotientFrame
end Transport
end Lifting
end SarnakK.PrimeTransfer.MarkWave
