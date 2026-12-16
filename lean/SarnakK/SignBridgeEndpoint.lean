module

public import SarnakK.SignBridgeCentre
public import SarnakK.RowSignDecay
public import SarnakK.PrefixMain

/-!
# Both conclusions from directional approximation and short-box decay

The same complex dictionary is used for the unweighted estimate
and, by real projection, the sign estimate. The latter is obtained
on every centred window from finite sampling, with no hypothesis
about the correlations of an ordinary limit law.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Topology

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)}

theorem BandApproximation.real (apx : BandApproximation e S) :
    BandApproximation e (realParts S) := by
  intro U k hk t ht
  filter_upwards [apx U k hk t ht] with i hi h hp hl hu
  exact real_cut_approximation (hi h hp hl hu)

end SarnakK.WeightedDescent.Harmonic

namespace SarnakK.Hecke
open NumberField Filter Topology PrimeTransfer PrimeClasses OrdinaryLaw
open WeightedDescent.Harmonic
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}

def BandData (e : Coordinates K) (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ r : ℕ, ∃ S : Set (𝓞 K → ℂ),
    sourceWaves K (W r) ⊆ S ∧ CutModel e S ∧ BandApproximation e S ∧
      MaximalTestDecay e (clipped S)

theorem BandData.maximal {e : Coordinates K} (h : BandData e W) :
    MaximalTestDecay e (pulledTests e W) := by
  refine maximalTestDecay_iff_sparse.mpr ?_
  intro r L hL H X hH hX hs ρ hρ δ hδ
  obtain ⟨S,hS,_,_,hdec⟩ := h r
  filter_upwards [maximalTestDecay_iff_sparse.mp hdec 0 L hL H X hH hX hs ρ hρ δ hδ]
    with j hj A hA w hw
  have hw' (n : ↥A) : (w n).val ∈ S := by
    apply hS
    simpa using translated_source (w n) (c := 1) norm_one 0
  exact hj A hA (fun n => ⟨(w n).val,clipped_in (hw' n),(w n).property.2⟩) hw

theorem finite_of_band (hm : MitsuiBalls K) (hw : BoundedWaves W)
    (h : ∀ e : Coordinates K, BandData e W) : FiniteWeightedSigns K W := by
  intro e _
  refine ⟨Set.univ,Filter.univ_mem,?_⟩
  intro Q _ r B hb
  obtain ⟨S,hS,model,apx,hdec⟩ := h e r
  have hs : realParts (sourceWaves K (W r)) ⊆ realParts S := by
    rintro g ⟨f,hf,he⟩
    exact ⟨f,hS hf,he⟩
  exact cut_centre (real_cut_model model (hS sourceWaves_one)) (realParts_real S)
    apx.real hm Q hb hs (hw.pulled e r) (real_cut_decay model hdec)

theorem both_of_band_approximation
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (h : Hypothesis K → ∀ e : Coordinates K, BandData e (unitWaves W)) :
    Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    have hw := (finite_of_band hm unitWaves_bounded (h hK)).weighted unitWaves_bounded
    have ho := observations_of_traces ((prefix_recovery K).source.sliding hm).traces hw
    refine both_of_even_recovery ?_ (even_of_observations (W:=unitWaves W)
      (fun r hr => unitWaves_inverse (inverse_of_cofinal hi r hr)) hm hv ho)
    exact fun _ e => shortBoxInput_of_interval e
      (fun r hr => unitWaves_inverse (inverse_of_cofinal hi r hr)) ((h hK e).maximal)
  exact ⟨fun hK => (hmain hK).1 hK,fun hK => (hmain hK).2 hK⟩

end SarnakK.Hecke
