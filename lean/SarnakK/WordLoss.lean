module

public import SarnakK.PinnedRow
public import SarnakK.OneWordFit

/-!
# Evaluate the losses before drawing the period

The selector may inspect the entire original point. Neither the
upper envelope nor the fit bound is required to hold simultaneously
for several independent draws of that point.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {k : ℕ} (B : RowFrame e k) (n : ℕ)
    (ν : Measure (TimedOrbit K))

def rowResidue (y : Y) : B.Period n := readIdeal e (rowIdeal B n) (rowIdeal_ne B n) y.2

def pinCost (g : Y → ℝ) (y : Y) : ℝ :=
  letI := B.qall n
  𝔼 z : B.Period n, g (pinnedPoint B n y z)

theorem pinCost_nonneg {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) (y : Y) :
    0 ≤ pinCost B n g y := by
  let _ := B.qall n
  exact Finset.expect_nonneg fun _ _ => hg _

theorem pinCost_transfer (hs : ∀ a, MeasurePreserving (timedShift e a) ν ν)
    (g : Y → ℝ) (hg : Integrable g ν) :
    Integrable (pinCost B n g) ν ∧ (∫ y, pinCost B n g y ∂ν) = ∫ y, g y ∂ν := by
  let _ := B.qall n
  exact ⟨pin_integrable e _ (rowIdeal_ne B n) hs g hg,
    pin_integral e _ (rowIdeal_ne B n) hs g hg⟩

def wordLoss (E : Finset (𝓞 K)) (pick : TimedOrbit K → B.J n) (y : Y) : ℝ :=
  enlargedCost (principalRow (B.T n)) (rowResidue B n y) (cube e (B.P n)) E
    (fun x => let a := B.f n (pick y) x + clipped ν x y
              a^2 + |a|)

theorem wordLoss_nonneg (E : Finset (𝓞 K)) (pick : TimedOrbit K → B.J n) (y : Y) :
    0 ≤ wordLoss B n ν E pick y :=
  enlargedCost_nonneg _ _ _ _ fun _ => add_nonneg (sq_nonneg _) (abs_nonneg _)

def wordTest (φ : 𝓞 K → ℂ) (y : Y) : ℝ :=
  ‖𝔼 x ∈ cube e (B.P n), (wordMark (principalRow (B.T n)) (rowResidue B n y) x : ℂ) *
    ((clipped ν x y : ℂ) * φ x)‖

variable (Ω : Set (Fin (Module.finrank ℚ K) → ℝ)) (j : 𝓞 K) (c : ℝ)
    (pick : TimedOrbit K → B.J n)

theorem pin_cost_fit (E : Finset (𝓞 K)) (s : Finset (𝓞 K))
    (hC : cube e (B.P n) ⊆ E)
    (hs : ∀ t ∈ s, ∀ p ∈ B.T n, ∀ x ∈ cube e (B.P n), x + (t-j)*p ∈ E) (y : Y) :
    let d := pinnedRow B n Ω ν j c pick y
    d.fit + d.gap s j ≤ (1 + (s.card : ℝ)) * pinCost B n (wordLoss B n ν E pick) y := by
  let _ := B.qall n
  let d := pinnedRow B n Ω ν j c pick y
  have he (z : B.Period n) :
      wordLoss B n ν E pick (pinnedPoint B n y z) = d.oneCost E z := by
    have hz : rowResidue B n (pinnedPoint B n y z) = z :=
      pin_residue e _ (rowIdeal_ne B n) y z
    rw [wordLoss,hz]
    rfl
  simp only [pinCost,he]
  exact d.fit_gap_of_oneCost E s j hC hs (fun _ _ _ _ => rfl)

theorem pin_cost_test {μ : Measure Y} (hs : ∀ a, MeasurePreserving (timedShift e a) μ μ)
    (S : Set (𝓞 K → ℂ)) (g : Y → ℝ) (h : ∀ᵐ y ∂μ, ∀ φ ∈ S, wordTest B n ν φ y ≤ g y) :
    ∀ᵐ y ∂μ, ∀ ψ : B.J n → 𝓞 K → ℂ, (∀ a, ψ a ∈ S) →
      (pinnedRow B n Ω ν j c pick y).score ψ ≤ pinCost B n g y := by
  let _ := B.qall n
  filter_upwards [pin_ae e _ (rowIdeal_ne B n) hs h] with y hy ψ hψ
  unfold RowSample.score pinCost
  refine Finset.expect_le_expect fun z _ => ?_
  have hc := hy z _ (hψ (pick (pinnedPoint B n y z)))
  have hz : rowResidue B n (pinnedPoint B n y z) = z :=
    pin_residue e _ (rowIdeal_ne B n) y z
  unfold pinnedPoint at hz
  rw [wordTest,hz] at hc
  exact hc

end SarnakK.OrdinaryLaw
