module

public import SarnakK.SeedMean
public import SarnakK.SeedLaw
public import SarnakK.SeedTransfer

/-!
# Cost of an initial record on an ordinary window

The fitting error is paid on a common lower window. The deletion terms
are paid on the upper law. Probability normalization is performed once.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField Filter MeasureTheory Sampling
open scoped Classical

variable {K T : Type} [Field K] [NumberField K] {J V : Finset K}
    [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
local notation "Y" => TimedOrbit K
local notation "D" => ((Fin (Module.finrank ℚ K) → ℝ) × ResidueTower K)
variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

set_option maxHeartbeats 1400000 in
theorem TimedSamples.seed_cost (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (I P : Finset (𝓞 K)) (hp : ∀ p : ↥P, p.val ≠ 0)
    (hs : ∀ p : ↥P, (timeMul e p.val) ⁻¹' Ω ⊆ Ψ)
    {f : D × (↥J → ℝ) → ℝ} (hf : Measurable f) (hF : ∀ u, |f u| ≤ 1)
    (r : T → Record J V) (t : Y → T) (ht : Measurable t)
    (d : ↥P → Y → ℝ) (hd : ∀ p, Integrable (d p) μ)
    {c : ℝ} (hc : 0 ≤ c)
    (hfit : ∀ᵐ y ∂μ, (r (t y)).loss (seedBit y) (fun i => prediction μ i y) ≤
      c * ∑ i ∈ I, ∑ p : ↥P, (seedError e μ (hp p) f (timedShift e i y) +
        d p (timedShift e i y))) :
    (∫ y, (r (t y)).loss (seedBit y) (fun i => prediction μ i y) ∂unitMass μ) ≤
      (μ.real Set.univ)⁻¹ * (c * (I.card * (P.card *
        (∫ z, (fitWord f z - prediction ν 0 z)^2 ∂ν) + ∑ p : ↥P, ∫ y, d p y ∂μ))) := by
  have hi : Integrable (fun y => (r (t y)).loss (seedBit y) (fun i => prediction μ i y)) μ :=
    loss_integrable r ht (fun i _ => measurable_seedBit i) (fun y i => prediction μ i y)
      (fun _ => integrable_condExp) (prediction_integrable_sq μ)
  have hu := integrate_majorant I Finset.univ (timedShift e)
    (fun i _ => h.stationary hΩ hb hR i) hi (fun p => seedError e μ (hp p) f) d
    (fun p _ => seedError_integrable e μ (hp p) hf hF) (fun p _ => hd p) hc
    (fun p _ => h.seedError_le hΩ hb hR hν hΨ (hp p) (hs p) hf hF) hfit
  rw [unitMass_integral]
  simp only [Finset.card_univ,Fintype.card_coe] at hu
  exact mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr measureReal_nonneg)

end SarnakK.OrdinaryLaw
