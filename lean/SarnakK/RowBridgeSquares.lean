module

public import SarnakK.WordEstimates
public import SarnakK.TraceLoss
public import SarnakK.TraceNormalization

/-!
# Recovering local words in weighted mean square

A word may be chosen independently for each sliding cube, with no
agreement on overlaps. The selector itself needs no measurability
provided the square loss has a measurable upper bound.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {W : ℕ → Set (ℤ → ℂ)} {M : ℝ} {L : UpperBox e Ω R U A}

def blockSquare (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ)
    (ν : Measure Y) (w : 𝓞 K → ℝ) (y : Y) : ℝ :=
  𝔼 i ∈ cube e P, traceWeight e T (timedShift e i y) *
    (w i + clipped ν 0 (timedShift e i y))^2

def blockLoad (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ) (y : Y) : ℝ :=
  𝔼 i ∈ cube e P, traceWeight e T (timedShift e i y)

theorem blockLoad_nonneg (e : Coordinates K) (T : Finset (𝓞 K)) (P : ℕ) (y : Y) :
    0 ≤ blockLoad e T P y :=
  Finset.expect_nonneg fun _ _ => traceWeight_nonneg _ _ _

theorem blockLoad_mean (L : UpperBox e Ω R U A) (D : BallCodes A)
    (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ) :
    (∫ y, blockLoad e (A.T (D.P n)) (D.P n) y ∂sampleLaw L D n) = 1 := by
  let f := traceWeight e (A.T (D.P n))
  let μ := sampleLaw L D n
  have he : (∫ y, f y ∂μ) = 1 := sample_traceWeight L D hR n
  have hf := integrable_of_integral_eq_one he
  have hs := sample_stationary L D hR n
  have hi (i) : Integrable (fun y => f (timedShift e i y)) μ :=
    (hs i).integrable_comp_of_integrable hf
  have h (i) : (∫ y, f (timedShift e i y) ∂μ) = 1 := by
    have ha : AEStronglyMeasurable f (μ.map (timedShift e i)) := by
      rw [(hs i).map_eq]
      exact hf.aestronglyMeasurable
    rw [← integral_map (hs i).measurable.aemeasurable ha,(hs i).map_eq,he]
  change (∫ y, 𝔼 i ∈ cube e (D.P n), f (timedShift e i y) ∂μ) = 1
  have hn : 0 < (cube e (D.P n)).card := by
    rw [card_cube]
    exact pow_pos (codes_positive D n) _
  simp only [Finset.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun i _ => hi i)]
  simp only [h,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact div_self (by positivity)

structure BlockFit (L : UpperBox e Ω R U A) where
  D : BallCodes A
  pick : ∀ n, Y → D.J n
  error : ℕ → Y → ℝ
  finite : ∀ n, Integrable (error n) (sampleLaw L D n)
  nonneg : ∀ n y, 0 ≤ error n y
  small : Tendsto (fun n => ∫ y, error n y ∂sampleLaw L D n) atTop (𝓝 0)
  fits : ∀ n, ∀ᵐ y ∂sampleLaw L D n,
    blockSquare e (A.T (D.P n)) (D.P n) (L.law (D.P n)) (D.f n (pick n y)) y ≤ error n y

variable (Z : BlockFit L)

def BlockFit.delta (n : ℕ) : ℝ :=
  Real.sqrt (∫ y, Z.error n y ∂sampleLaw L Z.D n) + 1 / ((n : ℝ) + 1)

theorem BlockFit.delta_pos (n : ℕ) : 0 < Z.delta n := by
  unfold delta
  positivity

theorem BlockFit.delta_small : Tendsto Z.delta atTop (𝓝 0) := by
  unfold delta
  simpa only [Real.sqrt_zero,zero_add] using
    Z.small.sqrt.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

def BlockFit.penalty (n : ℕ) (y : Y) : ℝ :=
  (1 + (Z.delta n)⁻¹) * Z.error n y +
    Z.delta n * blockLoad e (A.T (Z.D.P n)) (Z.D.P n) y

theorem BlockFit.penalty_nonneg (n : ℕ) (y : Y) : 0 ≤ Z.penalty n y :=
  add_nonneg (mul_nonneg (add_nonneg zero_le_one (inv_nonneg.mpr (Z.delta_pos n).le))
    (Z.nonneg n y)) (mul_nonneg (Z.delta_pos n).le (blockLoad_nonneg _ _ _ _))

theorem BlockFit.penalty_finite (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ) :
    Integrable (Z.penalty n) (sampleLaw L Z.D n) :=
  ((Z.finite n).const_mul _).add ((integrable_of_integral_eq_one
    (blockLoad_mean L Z.D hR n)).const_mul _)

theorem BlockFit.penalty_small (hR : Tendsto R (U : Filter ℕ) atTop) :
    Tendsto (fun n => ∫ y, Z.penalty n y ∂sampleLaw L Z.D n) atTop (𝓝 0) := by
  have ht := (Z.small.add Z.delta_small).add Z.delta_small
  rw [zero_add,zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg (Z.penalty_nonneg n)) ?_
  intro n
  have he := blockLoad_mean L Z.D hR n
  have hu := integrable_of_integral_eq_one he
  have hn := Z.delta_pos n
  let a := ∫ y, Z.error n y ∂sampleLaw L Z.D n
  have ha : 0 ≤ a := integral_nonneg (Z.nonneg n)
  have hs : Real.sqrt a ≤ Z.delta n := le_add_of_nonneg_right (by positivity)
  have hd : (Z.delta n)⁻¹ * a ≤ Z.delta n := by
    rw [inv_mul_le_iff₀ hn,← sq]
    exact (Real.sq_sqrt ha).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2)
  dsimp only [penalty]
  rw [integral_add ((Z.finite n).const_mul (1 + (Z.delta n)⁻¹)) (hu.const_mul (Z.delta n)),
    integral_const_mul,integral_const_mul,he,mul_one,add_mul,one_mul]
  exact add_le_add (add_le_add le_rfl hd) le_rfl

end SarnakK.OrdinaryLaw
