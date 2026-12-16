module

public import SarnakK.TowerScreenedConclusion
public import SarnakK.MarkWaveCentralDetection
public import SarnakK.HeckeBridgeRelativeTransport
public import SarnakK.CharBridgeConductorProof

/-!
# Eliminating the plane, strip bound and graph inputs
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

/-- The transport planes are constructed over K. The strip bound is
derived after specializing to a field satisfying the zero-free hypothesis.
Only central factorization, not graph detection, is used as input here. -/
theorem both_of_central (hi : InverseOrders Ψ)
    (hv : ∀ e : Coordinates K, KaiLinear e)
    (R : Realizes (AnyOrder Ψ)) (hc : Sized R) (ho : BoundedOrders R)
    (hd : ∀ (e : Coordinates K) (s : ℕ), CentralEstimate e (s^2))
    (hn : NonNormEquation K) (hr : RademacherBound K)
    (hg : Hypothesis K → ∀ e : Coordinates K, ScreenedWindows e) :
    Theorem12 K ∧ Theorem11 K := by
  suffices h : Theorem12 K from ⟨h,theorem11_of_theorem12 h⟩
  intro hK
  exact (both_of_screened hi hv R hc ho (fun e s => (hd e s).lie.graphs)
    (fun A e s => admits_planes A e (s^2)) hn.continuation (hn.conductor hr hK) hg).1 hK

end SarnakK.Hecke
