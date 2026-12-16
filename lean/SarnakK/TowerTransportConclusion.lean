module

public import SarnakK.TowerRegularConclusion
public import SarnakK.HeckeBridgeFlagProper
public import SarnakK.CharBridgeHigh

/-!
# From fixed-order detection, projected transport and regular window reduction to both statements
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

open MarkWave.Lifting.Bundle.Flag
local notation "V" => NumberField.mixedEmbedding.mixedSpace K

def RegularWindows (A : BallSupply K) (e : Coordinates K) : Prop :=
  ∀ a : ℕ, 0 < a → ∃ b : ℕ, 32 ≤ b ∧ RegularCommonReduction A e a b

theorem regular_comparisons_of_windows (hK : Hypothesis K) (hc : NormAlternative K)
    (hg : ConductorEstimate K) {e : Coordinates K} {A : BallSupply K}
    (ht : ThinBall A) (h : RegularWindows A e) : RegularComparisons e := by
  refine ⟨A,ht,fun a ha => ?_⟩
  obtain ⟨b,hb,hr⟩ := h a ha
  exact ⟨b,by omega,hr,fun _ _ _ _ _ => high_prime_region hK hc hg.broad ht hb⟩

/-- The outer prime ball is used for the ambient smooth sums. Only the
inner ball supplies graph labels. The scale exponent can depend on the
chosen pair of balls. -/
def NestedWindows (e : Coordinates K) : Prop :=
  ∀ U A : BallSupply K, ball (1:V) A.r ⊆ ball (1:V) (U.r/2) →
    ThinBall A → RegularWindows A e

theorem NestedWindows.obtain (hv : ∀ e : Coordinates K, KaiLinear e)
    (hK : Hypothesis K) (hc : NormAlternative K) (hg : ConductorEstimate K)
    {e : Coordinates K} (h : NestedWindows e) : RegularComparisons e := by
  obtain ⟨U,_⟩ := (hv e).balls.supply (U := Set.univ) Filter.univ_mem
  obtain ⟨A,hin,ht⟩ := (hv e).thin_supply (ball_mem_nhds (1:V) (half_pos U.pos))
  exact regular_comparisons_of_windows hK hc hg ht (h U A hin ht)

theorem both_of_transport (hi : InverseOrders Ψ)
    (hv : ∀ e : Coordinates K, KaiLinear e)
    (R : Realizes (AnyOrder Ψ)) (hc : Sized R) (ho : BoundedOrders R)
    (hd : ∀ (e : Coordinates K) (s : ℕ), Detections e (s^2))
    (hp : ∀ (A : BallSupply K) (e : Coordinates K) (s : ℕ), ProjectedTransport A e (s^2))
    (hn : NormAlternative K) (hl : ConductorEstimate K)
    (hg : Hypothesis K → ∀ e : Coordinates K, NestedWindows e) :
    Theorem12 K ∧ Theorem11 K := by
  exact both_of_regular_models hi hv R hc ho
    (fun A e s => proper_of_transport (hd e s) (hp A e s)) hl
    (fun hK e => (hg hK e).obtain hv hK hn hl)

end SarnakK.Hecke
