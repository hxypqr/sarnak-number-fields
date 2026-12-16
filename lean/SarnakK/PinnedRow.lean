module

public import SarnakK.PinnedMarks
public import SarnakK.RowPrediction

/-!
# The sampled row of an actual timed point

The choice of dictionary word is unrestricted here. The target
prediction and the comparison value do not depend on this choice.
Each row carries its own reciprocal norm in the amplitude.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {k : ℕ} (B : RowFrame e k) (n : ℕ)
    (Ω : Set (Fin (Module.finrank ℚ K) → ℝ)) (ν : Measure (TimedOrbit K))
    (j : 𝓞 K) (c : ℝ) (chooseWord : TimedOrbit K → B.J n)

def pinnedRow (y : Y) : RowSample B n where
  pick z := chooseWord (pinnedPoint B n y z)
  F z x := clipped ν x (pinnedPoint B n y z)
  u p := ((c / (Ideal.absNorm (Ideal.span {p}) : ℝ) * timeMask e Ω p y.1 : ℝ) : ℂ)
  V z i x t := -clipped ν (x.val + (t-j)*i.val) (pinnedPoint B n y z)

theorem pinnedRow_bounded (y : Y) :
    ∀ z i x t, |(pinnedRow B n Ω ν j c chooseWord y).V z i x t| ≤ 1 := by
  intro z i x t
  change |-clipped ν (x.val + (t-j)*i.val) (pinnedPoint B n y z)| ≤ 1
  rw [abs_neg]
  exact clipped_bound _ _ _

theorem pinnedRow_amplitude (hc : 0 < c)
    (hb : ∀ p ∈ B.T n, c ≤ (Ideal.absNorm (Ideal.span {p}) : ℝ)) (y : Y) :
    ∀ p ∈ B.T n, ‖(pinnedRow B n Ω ν j c chooseWord y).u p‖ ≤ 1 := by
  intro p hp
  have hq := hc.trans_le (hb p hp)
  change ‖((c / (Ideal.absNorm (Ideal.span {p}) : ℝ) * timeMask e Ω p y.1 : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (div_nonneg hc.le hq.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one hq).mpr (hb p hp))).trans
    (timeMask_bound _ _ _ _)

def predictionMean (s : Finset (𝓞 K)) (y : Y) : ℝ :=
  𝔼 i : ↥(B.T n), 𝔼 x : ↥(cube e (B.P n)), c * rowPrediction e Ω ν s j i.val x.val y

private theorem mean_complex {X : Type} [Fintype X] (f : X → ℝ) :
    ((𝔼 x, f x : ℝ) : ℂ) = 𝔼 x, (f x : ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]

variable [IsFiniteMeasure ν] {Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]

set_option maxHeartbeats 800000 in
theorem pinnedRow_value (s : Finset (𝓞 K)) (h : TimedSamples e Ψ R l ν)
    (hs : ∀ a, MeasurePreserving (timedShift e a) ν ν) :
    letI := B.qall n
    ∀ᵐ y ∂ν, (pinnedRow B n Ω ν j c chooseWord y).value s =
      ((𝔼 z : B.Period n, predictionMean B n Ω ν j c s (pinnedPoint B n y z) : ℝ) : ℂ) := by
  let _ := B.qall n
  filter_upwards [h.pinned_marks B n hs] with y hy
  unfold RowSample.value predictionMean
  simp only [mean_complex]
  refine Finset.expect_congr rfl fun z _ => Finset.expect_congr rfl fun i _ =>
    Finset.expect_congr rfl fun x _ => ?_
  have hne : principalRow (B.T n) i ≠ ⊥ :=
    fun he => rowIdeal_ne B n (bot_unique ((iInf_le (principalRow (B.T n)) i).trans_eq he))
  have hn : (Ideal.absNorm (principalRow (B.T n) i) : ℝ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr hne)
  rw [hy z i x]
  unfold pinnedRow rowPrediction
  simp only [pinnedPoint,pin_time,principalRow,← Complex.ofReal_prod,← Complex.ofReal_mul] at hn ⊢
  apply congrArg Complex.ofReal
  field_simp
  <;> ring

end SarnakK.OrdinaryLaw
