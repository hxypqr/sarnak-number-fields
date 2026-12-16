module

public import SarnakK.PrefixConclusion
public import SarnakK.SignBridgeResult
public import SarnakK.HeckeBridgeMatchedEndpoint

/-!
# The main implication after removing the prefix recovery input

Maximal decay enters twice, once for the local inverse theorem and
once for the last unweighted test after harmonic descent.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {W : ℕ → Set (ℤ → ℂ)}

theorem HarmonicSigns.of_maximal (h : HarmonicSigns K W) (hw : BoundedWaves W)
    (hd : ∀ e : Coordinates K, MaximalTestDecay e (pulledTests e W)) :
    WeightedSigns K W := by
  suffices hfin : FiniteWeightedSigns K W from hfin.weighted hw
  intro e hu
  obtain ⟨G,hG,hg⟩ := h e hu
  exact ⟨G,hG,fun Q hQ k B hb => (hg Q hQ k B hb).centre hb (hd e) (hw.pulled e k)⟩

theorem both_of_maximal_harmonic
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K, MaximalTestDecay e (pulledTests e (unitWaves W)))
    (ht : Hypothesis K → HarmonicSigns K (unitWaves W)) : Theorem12 K ∧ Theorem11 K := by
  have hmain (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    have hw := (ht hK).of_maximal unitWaves_bounded (hl hK)
    have ho := observations_of_traces ((prefix_recovery K).source.sliding hm).traces hw
    refine both_of_even_recovery ?_ (even_of_observations (W:=unitWaves W)
      (fun r hr => unitWaves_inverse (inverse_of_cofinal hi r hr)) hm hv ho)
    exact fun _ e => shortBoxInput_of_interval e
      (fun r hr => unitWaves_inverse (inverse_of_cofinal hi r hr)) (hl hK e)
  exact ⟨fun hK => (hmain hK).1 hK,fun hK => (hmain hK).2 hK⟩

theorem both_of_matched_harmonic
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiBalls K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (hl : Hypothesis K → ∀ e : Coordinates K,
      ∃ A : BallSupply K, A.MatchedData e (unitWaves W))
    (ht : Hypothesis K → HarmonicSigns K (unitWaves W)) : Theorem12 K ∧ Theorem11 K := by
  refine both_of_maximal_harmonic hi hm hv ?_ ht
  intro h e
  obtain ⟨A,hA⟩ := hl h e
  exact maximalTestDecay_of_sparse (sparse_of_separated hA.sparse)

end SarnakK.Hecke
