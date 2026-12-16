module

public import SarnakK.TowerTransportConclusion
public import SarnakK.MarkWaveSingleDetection
public import SarnakK.HeckeBridgeProjectionFinish
public import SarnakK.CharBridgeContinuation

/-!
# Reducing both conclusions to scalar recurrence, plane models and pointwise detection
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

open MarkWave.Lifting MarkWave.Lifting.Bundle.Flag

theorem both_of_plane_transport (hi : InverseOrders Ψ)
    (hv : ∀ e : Coordinates K, KaiLinear e)
    (R : Realizes (AnyOrder Ψ)) (hc : Sized R) (ho : BoundedOrders R)
    (hd : ∀ (e : Coordinates K) (s : ℕ), SingleDetection e (s^2))
    (hp : ∀ (A : BallSupply K) (e : Coordinates K) (s : ℕ), AdmitsPlanes A e (s^2))
    (hr : ∀ (A : BallSupply K) (e : Coordinates K) (s : ℕ), Transport.ScalarRecurrence A e (s^2))
    (hn : NonNormContinuation K) (hl : ConductorEstimate K)
    (hg : Hypothesis K → ∀ e : Coordinates K, NestedWindows e) :
    Theorem12 K ∧ Theorem11 K := by
  exact both_of_transport hi hv R hc ho (fun e s => (hd e s).detections)
    (fun A e s => projected_of_planes (hr A e s) (hp A e s)) hn.norm_alternative hl hg

end SarnakK.Hecke
