module

public import SarnakK.TowerOrderedConclusion
public import SarnakK.RaisingBridgeRegularDrop
public import SarnakK.MarkWaveArithmeticStart
public import SarnakK.CharBridgeBroadLow
public import SarnakK.CharBridgeConvexity

/-!
# Reduction to proper rational subgroups and horizontally regular common windows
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

def RegularComparisons (e : Coordinates K) : Prop :=
  ∃ A : BallSupply K, ThinBall A ∧ ∀ a : ℕ, 0 < a →
    ∃ b : ℕ, 1 < b ∧ RegularCommonReduction A e a b ∧
      ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J → ∀ r : ℕ, HighPrimeRegion A a b B J r

theorem RegularComparisons.final {e : Coordinates K} (h : RegularComparisons e) :
    FinalComparisons e := by
  obtain ⟨A,ht,h⟩ := h
  refine ⟨A,ht,fun a ha => ?_⟩
  obtain ⟨b,hb,hr,hu⟩ := h a ha
  exact ⟨b,hb,hr.common ht ha hb,hu⟩

/-- The degrees and filtration weights are bounded at each
fixed probe order, before any precision parameters are introduced. -/
def BoundedOrders (R : Realizes (AnyOrder Ψ)) : Prop :=
  ∀ m : ℕ, ∃ s : ℕ, MarkWave.Order (atOrder R m) s

theorem both_of_regular_models (hi : InverseOrders Ψ)
    (hv : ∀ e : Coordinates K, KaiLinear e)
    (R : Realizes (AnyOrder Ψ)) (hc : Sized R) (ho : BoundedOrders R)
    (hp : ∀ (A : BallSupply K) (e : Coordinates K) (s : ℕ),
      MarkWave.Lifting.Bundle.Tag.Proper (MarkWave.Lifting.Bundle.RationalFlag e (s^2)) A)
    (hl : ConductorEstimate K)
    (hg : Hypothesis K → ∀ e : Coordinates K, RegularComparisons e) :
    Theorem12 K ∧ Theorem11 K := by
  refine both_of_ordered_models hi hv R hc ?_ (fun _ => hl.broad.low)
    (fun hK e => (hg hK e).final)
  intro A e m
  obtain ⟨s,h⟩ := ho m
  exact h.starts_of_proper (sized_at hc m) (hp A e s)

end SarnakK.Hecke
