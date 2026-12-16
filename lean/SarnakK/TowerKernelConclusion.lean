module

public import SarnakK.TowerGraphConclusion
public import SarnakK.MarkWaveEntry
public import SarnakK.RowSignQuantitative
public import SarnakK.SignBridgeRangeProbe
public import SarnakK.CornerGraded

/-!
# Entering the group descent with both Gowers probes discharged
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open Malcev MarkWave WeightedDescent.Harmonic

variable {Ψ : Presentation → ℕ → Prop} {e : Coordinates K} {T : Finset Letter}
    {A : BallSupply K} {S : Set (𝓞 K → ℂ)} {u : ℕ} {R : Realizes Ψ}

theorem presented_rows (hi : QuantitativeInverseWhere Ψ)
    (hc : ∀ p v, Ψ p v → LatticeLaw p.chart)
    (hv : QuantitativeKai e) (hk : ProductKernel A e R) (hT : Presented Ψ T u) :
    RangeRows A e (weightedWaves e T (profile R hT)) := by
  obtain ⟨s,hs,hl⟩ := graded_local e (profile R hT) (T := T)
    (fun b hb => hc _ _ (hT b hb))
  exact hk.rows hT (range_probe_of_kai (by omega : 0 < s) (hl A)
    (hi.probe e (fun _ _ h => h)) hv)

theorem both_of_product_kernel (hi : QuantitativeInverseWhere Ψ)
    (hm : MitsuiEstimate K) (hv : ∀ e : Coordinates K, QuantitativeKai e)
    (R : Realizes Ψ) (hc : ∀ p v, Ψ p v → LatticeLaw p.chart)
    (hk : ∀ (A : BallSupply K) (e : Coordinates K), ProductKernel A e R)
    (hg : Hypothesis K → ∀ e : Coordinates K, ∀ T : Finset Letter, ∀ u, ∀ hT : Presented Ψ T u,
      ∃ A : BallSupply K, ThinBall A ∧ TowerNoDense A e (weightedWaves e T (profile R hT))) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_presented_rows hi hm hv R fun hK e T v ht =>
    ⟨fun A => presented_rows hi hc (hv e) (hk A e) ht,hg hK e T v ht⟩

end SarnakK.Hecke
