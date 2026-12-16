module

public import SarnakK.TimedStationarity
public import SarnakK.TimedBoxMass

/-!
# Averaging a one-site loss over a larger observation window

The word error is divided by the cardinality of the original cube,
even though the summation is over the enlarged centred cube.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open MeasureTheory Filter Topology PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "dK" => Module.finrank ℚ K

def slideCost (e : Coordinates K) (n : ℕ) (M : ℝ) (g : Y → ℝ) (y : Y) : ℝ :=
  (∑ i ∈ centredBox e (M*n), g (timedShift e i y)) / (cube e n).card

theorem slideCost_nonneg (e : Coordinates K) (n : ℕ) (M : ℝ)
    {g : Y → ℝ} (hg : ∀ y, 0 ≤ g y) (y : Y) : 0 ≤ slideCost e n M g y :=
  div_nonneg (Finset.sum_nonneg fun _ _ => hg _) (Nat.cast_nonneg _)

theorem slideCost_mean {e : Coordinates K} {μ : Measure Y}
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (n : ℕ) (M : ℝ) {g : Y → ℝ} (hg : Integrable g μ) :
    Integrable (slideCost e n M g) μ ∧
    (∫ y, slideCost e n M g y ∂μ) =
      ((centredBox e (M*n)).card / ((cube e n).card : ℝ)) * ∫ y, g y ∂μ := by
  let f (i : 𝓞 K) (y : Y) := g (timedShift e i y)
  have hi (i) : Integrable (f i) μ := (hs i).integrable_comp_of_integrable hg
  have he (i) : (∫ y, f i y ∂μ) = ∫ y, g y ∂μ := by
    have ha : AEStronglyMeasurable g (μ.map (timedShift e i)) :=
      (hs i).map_eq.symm ▸ hg.aestronglyMeasurable
    have h := integral_map (hs i).measurable.aemeasurable ha
    rw [(hs i).map_eq] at h
    exact h.symm
  constructor
  · exact (integrable_finsetSum _ (f := f) (fun i _ => hi i)).div_const _
  · unfold slideCost
    rw [integral_div,integral_finsetSum _ (f := f) (fun i _ => hi i)]
    simp only [he,Finset.sum_const,nsmul_eq_mul,div_mul_eq_mul_div]

theorem slide_ratio (e : Coordinates K) {n : ℕ} (hn : 0 < n) {M : ℝ} (hm : 0 ≤ M) :
    (centredBox e (M*n)).card / ((cube e n).card : ℝ) ≤ (2*M+1)^dK := by
  rw [centredBox_card,card_cube]
  push_cast
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hn)
  rw [div_le_iff₀ (by positivity),← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  linarith [Nat.floor_le (show 0 ≤ M*n by positivity)]

theorem slideCost_small {e : Coordinates K} {P : ℕ → ℕ} (hp : ∀ n, 0 < P n)
    {μ : ℕ → Measure Y} (hs : ∀ n i, MeasurePreserving (timedShift e i) (μ n) (μ n))
    {M : ℝ} (hm : 0 ≤ M) (g : ℕ → Y → ℝ) (hi : ∀ n, Integrable (g n) (μ n))
    (hg : ∀ n y, 0 ≤ g n y)
    (ht : Tendsto (fun n => ∫ y, g n y ∂μ n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ y, slideCost e (P n) M (g n) y ∂μ n) atTop (𝓝 0) := by
  have h := ht.const_mul ((2*M+1)^dK)
  rw [mul_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h ?_ ?_
  · exact fun n => integral_nonneg (slideCost_nonneg _ _ _ (hg n))
  · intro n
    dsimp only
    rw [(slideCost_mean (hs n) (P n) M (hi n)).2]
    exact mul_le_mul_of_nonneg_right (slide_ratio e (hp n) hm) (integral_nonneg (hg n))

end SarnakK.OrdinaryLaw
