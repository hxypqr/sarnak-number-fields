module

public import SarnakK.TowerPlaneConclusion
public import SarnakK.MarkWaveGraphDetection
public import SarnakK.EdgeModelDrop
public import SarnakK.CharBridgeRecFinal

/-!
# From graph detection, vector layers and screened comparisons to both conclusions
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

variable {Ψ : ℕ → Presentation → ℕ → Prop} {T : Finset Letter} {u m : ℕ}

open MarkWave.Lifting MarkWave.Lifting.Bundle.Flag ArchPeriod
local notation "V" => NumberField.mixedEmbedding.mixedSpace K

def ScreenedWindows (e : Coordinates K) : Prop :=
  ∀ A : BallSupply K, ThinBall A →
    ∀ a : ℕ, 0 < a → ∃ b : ℕ, 32 ≤ b ∧ ScreenedReduction A e a b

theorem ScreenedWindows.nested (hK : Hypothesis K) (hn : NonNormContinuation K)
    (hl : ConductorEstimate K) {e : Coordinates K} (h : ScreenedWindows e) :
    NestedWindows e := by
  intro U A hin hA a ha
  obtain ⟨b,hb,hr⟩ := h A hA a ha
  exact ⟨b,hb,(hr.noHorizontal hK hn.norm_alternative hl hin hA ha hb).regular ha⟩

theorem both_of_screened (hi : InverseOrders Ψ)
    (hv : ∀ e : Coordinates K, KaiLinear e)
    (R : Realizes (AnyOrder Ψ)) (hc : Sized R) (ho : BoundedOrders R)
    (hd : ∀ (e : Coordinates K) (s : ℕ), GraphDetection e (s^2))
    (hp : ∀ (A : BallSupply K) (e : Coordinates K) (s : ℕ), AdmitsPlanes A e (s^2))
    (hn : NonNormContinuation K) (hl : ConductorEstimate K)
    (hg : Hypothesis K → ∀ e : Coordinates K, ScreenedWindows e) :
    Theorem12 K ∧ Theorem11 K := by
  exact both_of_plane_transport hi hv R hc ho (fun e s => (hd e s).charts.single) hp
    (fun A e s => Transport.scalar_recurrence (hv e) A (s^2)) hn hl
    (fun hK e => (hg hK e).nested hK hn hl)

end SarnakK.Hecke
