module

public import SarnakK.Disjointness
public import SarnakK.Geometry
public import SarnakK.Hecke

/-!
# The two number-field assertions, and the implication between them

This module fixes the degree, chooses integral coordinates, and takes
all positive real dilations of a bounded set with null boundary. The
averages use the covolume-one normalization, also for null regions.
-/

@[expose] public section

namespace SarnakK
open Filter Topology MeasureTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K]

abbrev Coordinates (K : Type) [Field K] [NumberField K] :=
  𝓞 K ≃+ (Fin (Module.finrank ℚ K) → ℤ)

/-- Every number field has such coordinates, with no class-number restriction. -/
noncomputable def integralCoordinates (K : Type) [Field K] [NumberField K] : Coordinates K :=
  (Module.finBasisOfFinrankEq ℤ (𝓞 K) (NumberField.RingOfIntegers.rank K)).equivFun.toAddEquiv

variable (e : Coordinates K) (Ω : Set (Fin (Module.finrank ℚ K) → ℝ))

lemma regular_region (hΩ : Bornology.IsBounded Ω) (hboundary : volume (frontier Ω) = 0) :
    RegularWindows (region e Ω) (fun R => R ^ Module.finrank ℚ K) where
  pos := (eventually_gt_atTop (0 : ℝ)).mono fun _ hR => pow_pos hR _
  mass := region_card_bound e Ω hΩ
  shift := region_shift e Ω hΩ hboundary

/-- A shorter arithmetic target for disjointness alone. There is no
periodic multiplier, no mixing of weights and no odd-order condition. -/
theorem sarnak_of_even (hΩ : Bornology.IsBounded Ω) (hboundary : volume (frontier Ω) = 0)
    (w : Weight)
    (hc : EvenCorrelations (region e Ω) (fun R => R ^ Module.finrank ℚ K) (weight w))
    {X : Type} [MetricSpace X] [CompactSpace X]
    {T : 𝓞 K → X → X} (hT : IsContinuousAction T) (ht : ZeroEntropy (cube e) T)
    (f : X → ℂ) (hf : Continuous f) :
    Tendsto (fun R : ℝ => ⨆ x : X,
      ‖(∑ n ∈ region e Ω R, (weight w n : ℂ) * f (T n x)) /
        ((R ^ Module.finrank ℚ K : ℝ) : ℂ)‖) atTop (𝓝 0) :=
  disjoint_of_even (regular_region e Ω hΩ hboundary) (abs_weight_le_one w) hc
    (card_cube_tendsto e (Module.finrank_pos : 0 < Module.finrank ℚ K)) hT ht f hf

/-- Theorem 1.1 for this region and this weight, with the arithmetic input exposed. -/
theorem sarnak_of_affine (hΩ : Bornology.IsBounded Ω) (hboundary : volume (frontier Ω) = 0)
    (hc : AffineChowla (region e Ω) (fun R => R ^ Module.finrank ℚ K))
    (w : Weight) {X : Type} [MetricSpace X] [CompactSpace X]
    {T : 𝓞 K → X → X} (hT : IsContinuousAction T) (ht : ZeroEntropy (cube e) T)
    (f : X → ℂ) (hf : Continuous f) :
    Tendsto (fun R : ℝ => ⨆ x : X,
      ‖(∑ n ∈ region e Ω R, (weight w n : ℂ) * f (T n x)) /
        ((R ^ Module.finrank ℚ K : ℝ) : ℂ)‖) atTop (𝓝 0) :=
  sarnak_of_even e Ω hΩ hboundary w (hc.even_correlations w) hT ht f hf

/-- Arithmetic conclusion in Theorem 1.2, for all Jordan regions. -/
def OrdinaryChowla (e : Coordinates K) : Prop :=
  ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 →
    AffineChowla (region e Ω) (fun R => R ^ Module.finrank ℚ K)

/-- Dynamical conclusion in Theorem 1.1. -/
def UniformSarnak (e : Coordinates K) : Prop :=
  ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 → ∀ w : Weight,
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (T : 𝓞 K → X → X),
      IsContinuousAction T → ZeroEntropy (cube e) T →
      ∀ f : X → ℂ, Continuous f →
      Tendsto (fun R : ℝ => ⨆ x : X,
        ‖(∑ n ∈ region e Ω R, (weight w n : ℂ) * f (T n x)) /
          ((R ^ Module.finrank ℚ K : ℝ) : ℂ)‖) atTop (𝓝 0)

theorem chowla_implies_sarnak (h : OrdinaryChowla e) : UniformSarnak e := by
  intro U hU hbd w X _ _ T hT ht f hf
  exact sarnak_of_affine e U hU hbd (h U hU hbd) w hT ht f hf

/-- Statement of the manuscript's analytic number theory target. -/
def Theorem12 (K : Type) [Field K] [NumberField K] : Prop :=
  Hecke.Hypothesis K → ∀ e : Coordinates K, OrdinaryChowla e

/-- Statement of the manuscript's dynamical target. -/
def Theorem11 (K : Type) [Field K] [NumberField K] : Prop :=
  Hecke.Hypothesis K → ∀ e : Coordinates K, UniformSarnak e

/-- No analytic assumption enters the implication itself. -/
theorem theorem11_of_theorem12 (h : Theorem12 K) : Theorem11 K :=
  fun hK E => chowla_implies_sarnak E (h hK E)

end SarnakK
