module

public import SarnakK.TimedApproximation
public import SarnakK.TimedBalance
public import SarnakK.TimedRecovery
public import SarnakK.PrimeBias

/-!
# Recover the exterior predictions from a prime supply

A neighbourhood of one is fixed before the cylinder approximation.
The reciprocal mass threshold and the forbidden sites are chosen after
that approximation. This deduction works for the unweighted empirical
measures on bounded Jordan windows.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set MeasureTheory Filter Topology ColourMatrix Frequency PrimeTransfer OrdinaryLaw
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

/-- The same arithmetic supply suffices for the first lowering and
for the prediction step. The two arguments may use different windows. -/
def PrimeWindows (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ U ∈ 𝓝 (1 : mixedEmbedding.mixedSpace K), ∃ T : ℕ → Finset (𝓞 K),
    MitsuiLower T id atTop ∧
    (∀ n, ∀ y ∈ T n, (n : ℝ)⁻¹ • arch K y ∈ U) ∧
    (∀ n, Set.InjOn (fun y : 𝓞 K => Ideal.span ({y} : Set (𝓞 K))) ↑(T n)) ∧
    (∀ n, ∀ y ∈ T n, Prime (Ideal.span {y}) ∧
      (Ideal.absNorm (Ideal.span {y}) : ℝ) ∈ Icc
        (3/4 * (n : ℝ) ^ Module.finrank ℚ K) (5/4 * (n : ℝ) ^ Module.finrank ℚ K)) ∧
    DyadicGain T

theorem finite_origin_of_prime_windows (hs : PrimeWindows K)
    (e : Coordinates K) {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    {R : ℕ → ℝ} (hR : Tendsto R atTop atTop) {l : Ultrafilter ℕ}
    (hl : (l : Filter ℕ) ≤ atTop) {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    (hμ : TimedSamples e Ω R (l : Filter ℕ) μ) : FiniteApprox μ := by
  obtain ⟨U,hU,houter⟩ := timed_balance e
  obtain ⟨Ψ,hΨ,hb',hbal⟩ := houter Ω hΩ
  have ht := hR.mono_left hl
  obtain ⟨ν,hν,_⟩ := timed_limit e Ψ hΨ R l ht
  obtain ⟨T,hT,hmem,hi,hp,_⟩ := hs U hU
  obtain ⟨Q,hQ,hx⟩ := SwapPairs.geometric hT (c := 3/4) (C := 5/4)
    (by norm_num) (by norm_num)
    (Eventually.of_forall fun n y hy => (hp n y hy).2)
    (Eventually.of_forall fun n y hy => (hp n y hy).1)
    (Eventually.of_forall hi)
  refine hμ.finite_approx_by_exchange hΩ hb ht hν hΨ hb' ?_ hx
  intro n p hp' q hq'
  exact hbal (Q ^ n) (pow_pos (zero_lt_one.trans hQ) n) p q
    (hmem _ p hp') (hmem _ q hq')

theorem origin_of_prime_windows (hs : PrimeWindows K) : OriginRecovery K := by
  intro e Ω hΩ hb R hR l hl μ hμ
  exact (finite_origin_of_prime_windows hs e hΩ hb hR hl hμ).single

theorem hecke_origin (H : Hypothesis K) (hc : NormAlternative K) :
    ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    χ 1 = 1 ∧
    (∀ i ψ, MatchesRay 1 (angularFamily 1 i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T₀ C : ℝ}, 1 ≤ B → 1 ≤ T₀ → 0 ≤ C →
    (∀ i ψ, DiskGrowth (D i ψ) B (T₀ * (1 + (angHeight i : ℝ))) C) →
      PrimeWindows K ∧ OriginRecovery K := by
  obtain ⟨χ,D,hχ,hray,h⟩ := hecke_dyadic_gain H hc
  refine ⟨χ,D,hχ,hray,?_⟩
  intro B T₀ C hB hT₀ hC hg
  have hw : PrimeWindows K := h hB hT₀ hC hg
  exact ⟨hw,origin_of_prime_windows hw⟩

theorem both_of_prime_windows {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : Hypothesis K → PrimeWindows K)
    (hu : ∀ T : ℕ → Finset (𝓞 K), MitsuiLower T id atTop → DyadicGain T →
      ∀ e : Coordinates K, LoweredDecay T e (pulledTests e W))
    (hp : PredictedRows K W) : Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    obtain ⟨T,hT,_,_,_,hg⟩ := hs hK Set.univ univ_mem
    exact both_of_lowered_and_predicted hi (fun _ => ⟨T,hg,hu T hT hg⟩)
      (origin_of_prime_windows (hs hK)) hp
  exact ⟨fun hK => (hmain hK).1 hK,fun hK => (hmain hK).2 hK⟩

end SarnakK.Hecke
