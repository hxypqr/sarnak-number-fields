module

public import SarnakK.MarkWaveRowPolynomial

/-!
# Bounded composition without increasing the filtration degree
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open MvPolynomial NumberField Malcev Horizontal
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {I J L Ω : Type}
    {s b : ℕ} {w : I → ℕ} {v : J → ℕ} {u : L → ℕ}
    {x : Ω → I → ℝ} {y : Ω → J → ℝ} {z : Ω → L → ℝ}

theorem eval_subst (p : MvPolynomial J ℚ) (f : J → MvPolynomial I ℚ) (a : I → ℝ) :
    (bind₁ f p).eval₂ (algebraMap ℚ ℝ) a =
      p.eval₂ (algebraMap ℚ ℝ) (fun j => (f j).eval₂ (algebraMap ℚ ℝ) a) := by
  simpa only [aeval_def] using aeval_bind₁ a f p

theorem weighted_subst (e : Coordinates K) {d : ℕ} {p : MvPolynomial J ℚ}
    {f : J → MvPolynomial I ℚ} (hp : weightedTotalDegree v p ≤ d)
    (hf : ∀ j, weightedTotalDegree w (f j) ≤ v j) :
    weightedTotalDegree w (bind₁ f p) ≤ d := by
  apply recover_degree (e := e)
  intro a ha
  simp only [eval_subst]
  have h (j) : (Terms.monomials e (v j)).Spans
      (fun t => (f j).eval₂ (algebraMap ℚ ℝ) (a t)) := by
    simpa only [one_mul] using graded_eval₂ (algebraMap ℚ ℝ) (d := 1) (hf j)
      (x := a) (by simpa only [one_mul] using ha)
  simpa only [one_mul] using graded_eval₂ (algebraMap ℚ ℝ) (d := 1) hp
    (x := fun t j => (f j).eval₂ (algebraMap ℚ ℝ) (a t)) (by simpa only [one_mul] using h)

def FilteredFormula (s b : ℕ) (w : I → ℕ) (v : J → ℕ) (x : Ω → I → ℝ) (y : Ω → J → ℝ) :=
  ∀ j, ∃ p, PolySize s b p ∧ weightedTotalDegree w p ≤ v j ∧
    ∀ t, y t j = p.eval₂ (algebraMap ℚ ℝ) (x t)

theorem FilteredFormula.comp [Fintype I] [Fintype J] (e : Coordinates K)
    (f : FilteredFormula s b w v x y) (g : FilteredFormula s b v u y z)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b)
    (hw : ∀ i, 0 < w i) (hu : ∀ l, u l ≤ s) :
    FilteredFormula s (substitutionCost s b) w u x z := by
  choose p hp hd he using f
  intro l
  obtain ⟨q,hq,hv,hz⟩ := g l
  have hs := hq.compose hp hj hi
  have hdeg := weighted_subst e hv hd
  refine ⟨_,⟨(ordinary_le_weighted hw _).trans (hdeg.trans (hu l)),hs.num,hs.den⟩,hdeg,fun t => ?_⟩
  rw [hz,eval_subst,show y t = _ from funext (fun j => he j t)]

theorem FormulaOn.linear_comp [Fintype I] [Fintype J]
    (f : FormulaOn s b x y) (g : FormulaOn 1 b y z)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b) (hs : 0 < s) :
    FormulaOn s (substitutionCost s b) x z := by
  choose p hp he using f
  intro l
  obtain ⟨q,hq,hz⟩ := g l
  have hh := (hq.mono hs le_rfl).compose hp hj hi
  have hd := (substitution_degree p (fun j => (hp j).degree) q).trans
    (Nat.mul_le_mul_right s hq.degree)
  rw [one_mul] at hd
  refine ⟨_,⟨hd,hh.num,hh.den⟩,fun t => ?_⟩
  rw [hz,eval_subst,show y t = _ from funext (fun j => he j t)]

end SarnakK.PrimeTransfer.MarkWave
