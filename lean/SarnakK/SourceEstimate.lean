module

public import SarnakK.CommonSource
public import SarnakK.SlidingRecovery

/-!
# Transfer an unweighted average of recovery errors to the trace

The factor lost in normalization is fixed throughout the sequence.
No error estimate simultaneous over all primes is required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

def sourceMean (e : Coordinates K) (T : Finset (𝓞 K)) (μ : Measure Y) (F : Y → ℝ) : ℝ :=
  𝔼 p : ↥T, sourceSquare e p.val μ F

set_option maxHeartbeats 1500000 in
theorem UpperBox.traceSquare_le (L : UpperBox e Ω R U A) (D : BallCodes A)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hΨ : Bornology.IsBounded Ψ)
    (hμ : TimedSamples e Ψ R (U : Filter ℕ) μ)
    (hc : ∀ n : ℕ, ∀ p ∈ A.T n, (timeMul e p) ⁻¹' closedBall (0 : V) (L.B * n) ⊆ Ψ)
    (n : ℕ) (F : Y → ℝ) (hf : Measurable F) (hF : ∀ y, |F y| ≤ 1) :
    (∫ y, traceSquare e (A.T (D.P n)) (L.law (D.P n)) F y ∂sampleLaw L D n) ≤
      (5/4 / sampleFactor L) * sourceMean e (A.T (D.P n)) μ F := by
  let m := D.P n
  let T := A.T m
  let B := closedBall (0 : V) (L.B * m)
  have hp (i : ↥T) := (prime_sign (A.bounds m _ i.property).1).1
  have ht (i : ↥T) := timed_limit e ((timeMul e i.val) ⁻¹' B)
    (timeMul_preimage_bounded e (hp i) isBounded_closedBall) R U hR
  choose ξ hξ _ using ht
  have hsm (i : ↥T) : sourceSquare e i.val (ξ i) F ≤ sourceSquare e i.val μ F :=
    (hξ i).sourceSquare_mono hΨ (hc m _ i.property)
      (timeMul_preimage_null e (hp i) ((convex_closedBall _ _).addHaar_frontier volume))
      hR hμ _ F hf hF
  have hpos : 0 < (m : ℝ) := Nat.cast_pos.mpr (codes_positive D n)
  have hmass : 0 < sampleFactor L := sampleFactor_positive L
  have hrow (i : ↥T) :
      (Ideal.absNorm (Ideal.span ({i.val} : Set (𝓞 K))) : ℝ) * sourceSquare e i.val (ξ i) F ≤
      5/4 * (m : ℝ)^dK * sourceSquare e i.val μ F :=
    mul_le_mul (A.bounds m _ i.property).2.2 (hsm i)
      (sourceSquare_nonneg _ _ _ _) (by positivity)
  rw [sampleLaw,unitMass_integral,
    (L.samples m).traceSquare_integral isBounded_closedBall hR T
      (fun p h => (A.bounds m p h).1) ξ hξ F hf hF]
  refine (mul_le_mul_of_nonneg_left (Finset.expect_le_expect (fun i _ => hrow i))
    (inv_nonneg.mpr (sample_mass_positive L D hR n).le)).trans_eq ?_
  rw [L.mass hR (codes_positive D n)]
  change (sampleFactor L * (m : ℝ)^dK)⁻¹ *
    (𝔼 i : ↥T, 5/4 * (m : ℝ)^dK * sourceSquare e i.val μ F) =
      5/4 / sampleFactor L * sourceMean e T μ F
  rw [sourceMean,Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← Finset.mul_sum]
  have hne : Nonempty ↥T := D.available n
  have hcard : (Fintype.card ↥T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp
  <;> ring

set_option maxHeartbeats 1200000 in
theorem sliding_of_source (L : UpperBox e Ω R U A) (D : BallCodes A)
    (hR : Tendsto R (U : Filter ℕ) atTop) (hΨ : Bornology.IsBounded Ψ)
    (hμ : TimedSamples e Ψ R (U : Filter ℕ) μ)
    (hc : ∀ n : ℕ, ∀ p ∈ A.T n, (timeMul e p) ⁻¹' closedBall (0 : V) (L.B * n) ⊆ Ψ)
    (F : ℕ → Y → ℝ) (hf : ∀ n, Measurable (F n)) (hF : ∀ n y, |F n y| ≤ 1)
    (pick : ∀ n, Y → D.J n)
    (hw : ∀ n, ∀ᵐ y ∂(L.law (D.P n) : Measure Y), ∀ i ∈ cube e (D.P n),
      D.f n (pick n y) i = F n (timedShift e i y))
    (hs : Tendsto (fun n => sourceMean e (A.T (D.P n)) μ (F n)) atTop (𝓝 0)) :
    Nonempty (SlidingFit L) := by
  refine ⟨⟨D,F,hf,hF,pick,hw,?_⟩⟩
  have ht := hs.const_mul (5/4 / sampleFactor L)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => mul_nonneg (traceWeight_nonneg _ _ _) (sq_nonneg _))
    (fun n => L.traceSquare_le D hR hΨ hμ hc n (F n) (hf n) (hF n))

end SarnakK.OrdinaryLaw
