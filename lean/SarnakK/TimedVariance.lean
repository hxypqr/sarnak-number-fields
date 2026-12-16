module

public import SarnakK.TimedResidue
public import SarnakK.SwapMoments
public import SarnakK.TimedMove

/-!
# Moments of the visible divisibility marks

Read all the marks on the quotient by the product of the principal
ideals. The sampling law supplies coherence of these readings, and
translation invariance supplies uniformity on the common quotient.
Pairwise coprimality enters only in the finite second-moment calculation.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory
open scoped NumberField Classical BigOperators

variable {K ι : Type} [Field K] [NumberField K] [Fintype ι]
    {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

/-- On any common nonzero modulus, the sum of the marks is the count
of hits on the finite quotient, with no normalization. -/
theorem TimedSamples.markBase_count (h : TimedSamples e Ω R l μ)
    (p : ι → 𝓞 K) (hn : ∀ i, Ideal.span {p i} ≠ ⊥)
    {T : Ideal (𝓞 K)} (hT : T ≠ ⊥) (hp : ∀ i, T ≤ Ideal.span {p i}) :
    ∀ᵐ x ∂μ, (∑ i, markBase e (p i) (timedData K x)) =
      swapCount (fun i => Ideal.span {p i}) hp (readIdeal e T hT x.2) := by
  have hproj : ∀ᵐ x ∂μ, ∀ i, Ideal.Quotient.factor (hp i) (readIdeal e T hT x.2) =
      readIdeal e (Ideal.span {p i}) (hn i) x.2 :=
    ae_all_iff.mpr (fun i => h.readIdeal_factor hT (hn i) (hp i))
  filter_upwards [hproj] with x hx
  unfold swapCount
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : p i ≠ 0 := mt Ideal.span_singleton_eq_bot.mpr (hn i)
  have hi : (Ideal.absNorm (Ideal.span {p i}) : ℝ) ≠ 0 := by
    exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.mp (hn i))
  rw [markBase_timedData e (p i) hpi, dividesState, idealMark, hx i]
  split
  · exact (inv_mul_cancel₀ hi).symm
  · exact (mul_zero _).symm

/-- Transfer arbitrary functions of the count, including both
centered and uncentered powers. -/
theorem TimedSamples.markBase_integral (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (p : ι → 𝓞 K) (hn : ∀ i, Ideal.span {p i} ≠ ⊥)
    {T : Ideal (𝓞 K)} (hT : T ≠ ⊥) (hp : ∀ i, T ≤ Ideal.span {p i})
    [Fintype (𝓞 K ⧸ T)] (f : ℝ → ℝ) :
    (∫ x, f (∑ i, markBase e (p i) (timedData K x)) ∂μ) =
      μ.real Set.univ * (𝔼 z, f (swapCount (fun i => Ideal.span {p i}) hp z)) := by
  refine Eq.trans ?_ (timed_residue_integral e μ hs T hT
    (fun z => f (swapCount (fun i => Ideal.span {p i}) hp z)))
  exact integral_congr_ae ((h.markBase_count p hn hT hp).mono fun _ hx => congrArg f hx)

private theorem TimedSamples.markBase_bound (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (p : ι → 𝓞 K) (hn : ∀ i, Ideal.span {p i} ≠ ⊥)
    (f : ℝ → ℝ) (C : ℝ)
    (hf : ∀ (T : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ T)] (hp : ∀ i, T ≤ Ideal.span {p i}),
      (𝔼 z, f (swapCount (fun i => Ideal.span {p i}) hp z)) ≤ C) :
    (∫ x, f (∑ i, markBase e (p i) (timedData K x)) ∂μ) ≤ μ.real Set.univ * C := by
  let P (i : ι) : Ideal (𝓞 K) := Ideal.span {p i}
  let T := ∏ i, P i
  have hnorm : Ideal.absNorm T ≠ 0 := by
    unfold T
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Ideal.absNorm_eq_zero_iff.not.mpr (hn i)
  have hT : T ≠ ⊥ := Ideal.absNorm_eq_zero_iff.not.mp hnorm
  have hp (i : ι) : T ≤ P i := by
    unfold T
    exact Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))
  have : Finite (𝓞 K ⧸ T) := (Ideal.absNorm_ne_zero_iff T).mp hnorm
  let _ := Fintype.ofFinite (𝓞 K ⧸ T)
  rw [h.markBase_integral hs p hn hT hp f]
  exact mul_le_mul_of_nonneg_left (hf T hp) measureReal_nonneg

/-- The centering uses the actual mass of the chosen list, even
when its normalizing constant also counts other primes. -/
theorem TimedSamples.markBase_variance (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (p : ι → 𝓞 K) (hn : ∀ i, Ideal.span {p i} ≠ ⊥)
    (hc : Pairwise (fun i j => IsCoprime (Ideal.span {p i}) (Ideal.span {p j})))
    {M : ℝ} (hM : 0 < M) (hm : swapMass (fun i => Ideal.span {p i}) ≤ M) :
    (∫ x, ((∑ i, markBase e (p i) (timedData K x) / M) -
      swapMass (fun i => Ideal.span {p i}) / M) ^ 2 ∂μ) ≤ μ.real Set.univ * (1 / M) := by
  have hb := h.markBase_bound hs p hn
    (fun t => (t / M - swapMass (fun i => Ideal.span {p i}) / M) ^ 2) (1 / M) (by
      intro T inst hp
      exact swapCount_normalized_variance (fun i => Ideal.span {p i}) hp hn hc hM hm)
  simpa only [Finset.sum_div] using hb

theorem TimedSamples.markBase_second (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (p : ι → 𝓞 K) (hn : ∀ i, Ideal.span {p i} ≠ ⊥)
    (hc : Pairwise (fun i j => IsCoprime (Ideal.span {p i}) (Ideal.span {p j})))
    {M : ℝ} (hM : 0 < M) (hm : swapMass (fun i => Ideal.span {p i}) ≤ M) :
    (∫ x, (∑ i, markBase e (p i) (timedData K x) / M) ^ 2 ∂μ) ≤
      μ.real Set.univ * (1 + 1 / M) := by
  have hb := h.markBase_bound hs p hn (fun t => (t / M) ^ 2) (1 + 1 / M) (by
    intro T inst hp
    exact swapCount_normalized_second (fun i => Ideal.span {p i}) hp hn hc hM hm)
  simpa only [Finset.sum_div] using hb

end SarnakK.OrdinaryLaw
