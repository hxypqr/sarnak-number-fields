module

public import SarnakK.TraceLoss
public import SarnakK.ProjectedCost
public import SarnakK.WordEstimates

/-!
# Reduction to one-site reconstruction and a weighted sign estimate

The reconstruction uses no tests. The sign estimate uses no
dictionary. Both estimates are evaluated under the same sequence
of upper laws.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {W : ℕ → Set (ℤ → ℂ)} {M : ℝ} {L : UpperBox e Ω R U A}

structure TraceFit (L : UpperBox e Ω R U A) (M : ℝ) where
  D : BallCodes A
  F : ℕ → Y → ℝ
  pick : ∀ n, Y → D.J n
  codes : ∀ n, ∀ᵐ y ∂(L.law (D.P n) : Measure Y), ∀ i ∈ centredBox e (M * D.P n),
    D.f n (pick n y) i = F n (timedShift e i y)
  finite : ∀ n, Integrable (traceLoss e (A.T (D.P n)) (L.law (D.P n)) (F n)) (sampleLaw L D n)
  small : Tendsto (fun n =>
    ∫ y, traceLoss e (A.T (D.P n)) (L.law (D.P n)) (F n) y ∂sampleLaw L D n) atTop (𝓝 0)

structure SignEnvelope (L : UpperBox e Ω R U A) (W : ℕ → Set (ℤ → ℂ)) where
  H : ℕ → ℕ → Y → ℝ
  nonneg : ∀ c p y, 0 ≤ H c p y
  finite : ∀ c p, 0 < p → Integrable (H c p) (L.law p : Measure Y)
  dominates : ∀ c p, 0 < p → ∀ᵐ y ∂(L.law p : Measure Y), ∀ φ ∈ pulledTests e W c,
    traceTest e (A.T p) p φ y ≤ H c p y
  small : ∀ c, Tendsto (fun p =>
    ∫ y, H c p y ∂unitMass (L.law p : Measure Y)) atTop (𝓝 0)

variable (Z : TraceFit L M) (G : SignEnvelope L W)

def TraceFit.error (n : ℕ) : Y → ℝ :=
  traceLoss e (A.T (Z.D.P n)) (L.law (Z.D.P n)) (Z.F n)

def TraceFit.cost (G : SignEnvelope L W) : ℕ → ℕ → Y → ℝ
  | 0, n => slideCost e (Z.D.P n) M (Z.error n)
  | c+1, n => projectedCost (L.law (Z.D.P n)) (G.H c (Z.D.P n))

theorem TraceFit.cost_small (hR : Tendsto R (U : Filter ℕ) atTop) (hM : 0 ≤ M)
    (c : ℕ) : Tendsto (fun n => ∫ y, Z.cost G c n y ∂sampleLaw L Z.D n) atTop (𝓝 0) := by
  cases c with
  | zero =>
    exact slideCost_small (codes_positive Z.D) (sample_stationary L Z.D hR) hM Z.error
      Z.finite (fun _ => traceLoss_nonneg _ _ _ _) Z.small
  | succ c =>
    refine ((G.small c).comp Z.D.large).congr' (Eventually.of_forall fun n => ?_)
    exact (projectedCost_mean (L.law (Z.D.P n)) (G.H c (Z.D.P n))
      (Eventually.of_forall (G.nonneg _ _))).symm

set_option maxHeartbeats 2000000 in
theorem SignEnvelope.word_bound (D : BallCodes A)
    (he : ∀ p, FieldExterior (L.law p : Measure Y)) (c n : ℕ) :
    ∀ᵐ y ∂sampleLaw L D n, ∀ φ ∈ pulledTests e W c,
      wordTest (D.frame e 0) n (L.law (D.P n)) φ y ≤
        projectedCost (L.law (D.P n)) (G.H c (D.P n)) y := by
  have hp := codes_positive D n
  have htest : ∀ᵐ y ∂(L.law (D.P n) : Measure Y), ∀ φ ∈ pulledTests e W c,
      signTest (D.frame e 0) n φ y ≤ G.H c (D.P n) y := by
    filter_upwards [(L.samples (D.P n)).traceTest_eq (D.frame e 0) n,
      G.dominates c (D.P n) hp] with y h₁ h₂ φ hφ
    exact (h₁ φ).trans_le (h₂ φ hφ)
  exact projectedCost_dominates (L.law (D.P n)) (G.H c (D.P n))
    (D.frame e 0) n (he (D.P n)) (pulledTests e W c) (G.finite c (D.P n) hp) htest

set_option maxHeartbeats 2000000 in
def TraceFit.estimates (hR : Tendsto R (U : Filter ℕ) atTop) (hM : 0 ≤ M)
    (he : ∀ p, FieldExterior (L.law p : Measure Y)) :
    WordEstimates L W M where
  D := Z.D
  pick := Z.pick
  cost := Z.cost G
  finite c n := by
    cases c with
    | zero => exact (slideCost_mean (sample_stationary L Z.D hR n) _ _ (Z.finite n)).1
    | succ c => exact projectedCost_integrable _ _ (sample_mass_positive L Z.D hR n)
  nonneg c n y := by
    cases c with
    | zero => exact slideCost_nonneg _ _ _ (traceLoss_nonneg _ _ _ _) y
    | succ c => exact projectedCost_nonneg _ _ y
  small := Z.cost_small G hR hM
  fit n := by
    have ht := (L.samples (Z.D.P n)).wordLoss_eq (Z.D.frame e 0) n
      Metric.isBounded_closedBall ((convex_closedBall _ _).addHaar_frontier volume)
      hR M (Z.F n) (Z.pick n) (Z.codes n)
    exact unitMass_ae (ht.mono fun _ h => h.le)
  test c n := G.word_bound Z.D he c n

end SarnakK.OrdinaryLaw
