module

public import SarnakK.TraceSquare
public import SarnakK.TraceEndpoint
public import SarnakK.TiledCodes

/-!
# Recovery on a single fundamental cube

The observation has to be encoded only on the original cube. Tiling
takes care of all fixed shifts in the correlation. The sole accuracy
requirement is a weighted mean square at the origin.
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
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K} {L : UpperBox e Ω R U A}

structure SlidingFit (L : UpperBox e Ω R U A) where
  D : BallCodes A
  F : ℕ → Y → ℝ
  measurable : ∀ n, Measurable (F n)
  bounded : ∀ n y, |F n y| ≤ 1
  pick : ∀ n, Y → D.J n
  words : ∀ n, ∀ᵐ y ∂(L.law (D.P n) : Measure Y), ∀ i ∈ cube e (D.P n),
    D.f n (pick n y) i = F n (timedShift e i y)
  small : Tendsto (fun n =>
    ∫ y, traceSquare e (A.T (D.P n)) (L.law (D.P n)) (F n) y ∂sampleLaw L D n) atTop (𝓝 0)

variable (Z : SlidingFit L) (hR : Tendsto R (U : Filter ℕ) atTop)

include hR in
theorem SlidingFit.small_loss :
    Tendsto (fun n => ∫ y, traceLoss e (A.T (Z.D.P n)) (L.law (Z.D.P n)) (Z.F n) y
      ∂sampleLaw L Z.D n) atTop (𝓝 0) := by
  have ht := Z.small.add Z.small.sqrt
  rw [Real.sqrt_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => integral_nonneg (traceLoss_nonneg _ _ _ _)) ?_
  intro n
  exact (traceLoss_of_square (ν := (L.law (Z.D.P n) : Measure Y))
    (sample_traceWeight L Z.D hR n) (Z.measurable n) (Z.bounded n)).2

set_option maxHeartbeats 1500000 in
def SlidingFit.trace (hR : Tendsto R (U : Filter ℕ) atTop) {M : ℝ} (hM : 0 ≤ M) :
    TraceFit L M where
  D := Z.D.enlarge e M
  F := Z.F
  pick := tilePick Z.D e M Z.pick
  codes n := tilePick_spec Z.D e M hM Z.pick n (codes_positive Z.D n)
    (L.stationary hR _) (Z.F n) (Z.words n)
  finite n := (traceLoss_of_square (ν := (L.law (Z.D.P n) : Measure Y))
    (sample_traceWeight L Z.D hR n) (Z.measurable n) (Z.bounded n)).1
  small := Z.small_loss hR

def SlidingRecovery (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ e : Coordinates K, ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ),
    Bornology.IsBounded Ω → volume (frontier Ω) = 0 →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ U : Ultrafilter ℕ, (U : Filter ℕ) ≤ atTop →
    ∃ G ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K),
    ∀ A : BallSupply K, Metric.ball (1 : mixedEmbedding.mixedSpace K) A.r ⊆ G →
    ∀ L : UpperBox e Ω R U A, (∀ p, FieldExterior (L.law p : Measure (TimedOrbit K))) →
    Nonempty (SlidingFit L)

theorem SlidingRecovery.traces (h : SlidingRecovery K) : TraceRecovery K := by
  intro e Ω hΩ hb R hR U hu
  obtain ⟨G,hG,hg⟩ := h e Ω hΩ hb R hR U hu
  refine ⟨G,hG,?_⟩
  intro A hA L he M hM
  obtain ⟨Z⟩ := hg A hA L he
  exact ⟨Z.trace (hR.mono_left hu) (zero_le_one.trans hM)⟩

end SarnakK.OrdinaryLaw
