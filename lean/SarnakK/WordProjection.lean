module

public import SarnakK.SignProjection
public import SarnakK.WordLoss

/-!
# A maximal weighted estimate for signs gives the one for words

The tests need not form a countable family. We use continuity of
the finite pairing on the space of all test functions, with its
topology of pointwise convergence.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {k : ℕ} (B : RowFrame e k) (n : ℕ)
local notation "Y" => TimedOrbit K

def signTest (φ : 𝓞 K → ℂ) (y : Y) : ℝ :=
  ‖𝔼 x ∈ cube e (B.P n), (wordMark (principalRow (B.T n)) (rowResidue B n y) x : ℂ) *
    ((timedSign (x : K) y : ℂ) * φ x)‖

def coefficient (φ : 𝓞 K → ℂ) (i : 𝓞 K) (z : B.Period n) : ℂ :=
  (wordMark (principalRow (B.T n)) z i : ℂ) * φ i / (cube e (B.P n)).card

theorem coefficient_sum (φ : 𝓞 K → ℂ) (z : B.Period n) (f : 𝓞 K → ℝ) :
    (∑ i ∈ cube e (B.P n), f i • coefficient B n φ i z) =
      𝔼 i ∈ cube e (B.P n), (wordMark (principalRow (B.T n)) z i : ℂ) *
        ((f i : ℂ) * φ i) := by
  rw [Finset.expect_eq_sum_div_card,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by
    rw [coefficient,Complex.real_smul]
    ring

variable (ν : Measure (TimedOrbit K)) [IsFiniteMeasure ν]

theorem wordTest_continuous (y : Y) :
    Continuous (fun φ => wordTest B n ν φ y) := by
  simp only [wordTest,Finset.expect_eq_sum_div_card]
  fun_prop

theorem project_word (h : FieldExterior ν) (φ : 𝓞 K → ℂ)
    {H : Y → ℝ} (hH : Integrable H ν) (hb : ∀ᵐ y ∂ν, signTest B n φ y ≤ H y) :
    ∀ᵐ y ∂ν, wordTest B n ν φ y ≤ ν[H | predictionField ν] y := by
  let _ := B.qall n
  have ht := h.project_residue e (rowIdeal B n) (rowIdeal_ne B n) ν (cube e (B.P n))
    (coefficient B n φ) hH
  have he (y : Y) (f : 𝓞 K → ℝ) := coefficient_sum B n φ (rowResidue B n y) f
  unfold rowResidue at he
  refine (ht (hb.mono fun y hy => ?_)).mono ?_
  · rw [he y (fun i => timedSign (i : K) y)]
    exact hy
  · intro y hy
    rw [he y (fun i => clipped ν i y)] at hy
    exact hy

theorem project_all_words (h : FieldExterior ν) (S : Set (𝓞 K → ℂ))
    {H : Y → ℝ} (hH : Integrable H ν)
    (hb : ∀ᵐ y ∂ν, ∀ φ ∈ S, signTest B n φ y ≤ H y) :
    ∀ᵐ y ∂ν, ∀ φ ∈ S, wordTest B n ν φ y ≤ ν[H | predictionField ν] y := by
  letI : Countable (𝓞 K) := e.injective.countable
  exact simultaneous_test S (fun y φ => wordTest B n ν φ y) (ν[H | predictionField ν])
    (wordTest_continuous B n ν) fun φ hφ =>
      project_word B n ν h φ hH (hb.mono fun _ hy => hy φ hφ)

end SarnakK.OrdinaryLaw
