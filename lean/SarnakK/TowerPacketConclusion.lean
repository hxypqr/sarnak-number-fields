module

public import SarnakK.TowerCentralConclusion
public import SarnakK.RealizeKInverse
public import SarnakK.DetectKIntegral
public import SarnakK.AnalyticKConductor
public import SarnakK.KaiKMain
public import SarnakK.PhaseKReduction

/-!
# A pointwise inverse input and the packet reduction suffice for both theorems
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

open MarkWave.Lifting MarkWave.Lifting.Bundle.Flag ArchPeriod
local notation "V" => NumberField.mixedEmbedding.mixedSpace K

/-- Specify only the vertical reduction on a thin supply. The outer ball
and the analytic estimates needed to manufacture the graph are not data
of this proposition. -/
def PacketWindows (e : Coordinates K) : Prop :=
  ∀ A : BallSupply K, ThinBall A →
    ∀ a : ℕ, 0 < a → ∃ b : ℕ, 32 ≤ b ∧ PacketReduction A e a b

theorem PacketWindows.nested (hK : Hypothesis K) (hn : NormAlternative K)
    (hl : ConductorEstimate K) {e : Coordinates K} (h : PacketWindows e) :
    NestedWindows e := by
  intro U A hin hA a ha
  obtain ⟨b,hb,hr⟩ := h A hA a ha
  exact ⟨b,hb,((hr.vertical hK hn hl hin hA ha hb).noHorizontal hA ha (by omega)).regular ha⟩

/-- The three realization obligations are discharged by selecting one
finite table per code. Projection and graph detection are derived, and
the analytic bounds are proved from the completed functional equation. -/
theorem both_of_nested_inputs (hi : CoordinateInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), IntegralCentralEstimate e (s^2))
    (hn : CompletedHecke K)
    (hg : Hypothesis K → ∀ e : Coordinates K, NestedWindows e) :
    Theorem12 K ∧ Theorem11 K := by
  obtain ⟨Ψ,hi',R,hc,ho⟩ := hi.reduction
  suffices h : Theorem12 K from ⟨h,theorem11_of_theorem12 h⟩
  intro hK
  exact (both_of_transport hi' hv.all_bases R hc ho
    (fun e s => (hd e s).central.detections)
    (fun A e s => projected_of_kai (hv.all_bases e) A (s^2))
    (hn.equation hK).alternative (hn.conductor hK) hg).1 hK

theorem both_of_packets (hi : CoordinateInverse)
    (hv : Kai.Simultaneous (integralCoordinates K))
    (hd : ∀ (e : Coordinates K) (s : ℕ), IntegralCentralEstimate e (s^2))
    (hn : CompletedHecke K)
    (hg : Hypothesis K → ∀ e : Coordinates K, PacketWindows e) :
    Theorem12 K ∧ Theorem11 K :=
  both_of_nested_inputs hi hv hd hn fun hK e =>
    (hg hK e).nested hK (hn.equation hK).alternative (hn.conductor hK)

end SarnakK.Hecke
