module

public import SarnakK.WordLoss

/-!
# The intrinsic weight of an upper point

No auxiliary CRT quotient appears in this function. On the sampled
law one common exceptional null set works for every integral shift.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory
open scoped Classical NumberField BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

def traceWeight (e : Coordinates K) (T : Finset (𝓞 K)) (y : Y) : ℝ :=
  𝔼 p : ↥T, (Ideal.absNorm (Ideal.span ({p.val} : Set (𝓞 K))) : ℝ) *
    markBase e p.val (timedData K y)

theorem traceWeight_nonneg (e : Coordinates K) (T : Finset (𝓞 K)) (y : Y) :
    0 ≤ traceWeight e T y :=
  Finset.expect_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (markBase_nonneg _ _ _)

theorem traceWeight_measurable (e : Coordinates K) (T : Finset (𝓞 K)) :
    Measurable (traceWeight e T) := by
  unfold traceWeight
  simp only [Fintype.expect_eq_sum_div_card]
  refine Measurable.div_const (Finset.measurable_sum _ fun i _ => ?_) _
  exact measurable_const.mul ((measurable_markBase e i.val).comp (measurable_timedData K))

variable {e : Coordinates K} {k : ℕ} (B : RowFrame e k) (n : ℕ)
    {Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {ν : Measure (TimedOrbit K)} [IsFiniteMeasure ν]

theorem TimedSamples.traceWeight_eq (h : TimedSamples e Ψ R l ν) :
    ∀ᵐ y ∂ν, ∀ i : 𝓞 K, traceWeight e (B.T n) (timedShift e i y) =
      wordMark (principalRow (B.T n)) (rowResidue B n y) i := by
  have hi (p : ↥(B.T n)) :=
    h.shifted_mark (rowIdeal B n) (rowIdeal_ne B n) p.val (iInf_le (principalRow (B.T n)) p)
  filter_upwards [ae_all_iff.mpr hi] with y hy i
  unfold traceWeight wordMark
  refine Finset.expect_congr rfl fun p _ => ?_
  unfold rowResidue principalRow
  rw [hy p i]
  rw [mul_ite,mul_one,mul_zero]
  <;> split_ifs <;> first | rfl | contradiction

theorem TimedSamples.clipped_shift (h : TimedSamples e Ψ R l ν)
    (hΨ : Bornology.IsBounded Ψ) (hb : volume (frontier Ψ) = 0) (hR : Tendsto R l atTop)
    (i : 𝓞 K) :
    ∀ᵐ y ∂ν, clipped ν 0 (timedShift e i y) = clipped ν i y := by
  filter_upwards [h.prediction_shift hΨ hb hR i 0] with y hy
  simp only [Function.comp_apply,zero_add] at hy
  simp only [clipped,map_zero,hy]

end SarnakK.OrdinaryLaw
