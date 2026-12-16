module

public import SarnakK.TowerOrders
public import SarnakK.CharBridgeArch
public import SarnakK.RowSignBallSupply
public import SarnakK.RaisingBridgeLawDrop

/-!
# A common graded realization for every fixed pair of probe orders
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

/-- The large-prime exponent is selected before the final window
parameters. The witness may be a different thin ball for each basis. -/
def FinalComparisons (e : Coordinates K) : Prop :=
  ∃ A : BallSupply K, ThinBall A ∧ ∀ a : ℕ, 0 < a →
    ∃ b : ℕ, 1 < b ∧ CommonNilReduction A e a b ∧
      ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J → ∀ r : ℕ, HighPrimeRegion A a b B J r

theorem FinalComparisons.input (hK : Hypothesis K) (hl : LowConductor K)
    {e : Coordinates K} (hf : FinalComparisons e) :
    ∃ A : BallSupply K, ThinBall A ∧ ComparisonInput A e := by
  obtain ⟨A,ha,h⟩ := hf
  refine ⟨A,ha,?_⟩
  intro a hp
  obtain ⟨b,hb,hr,hu⟩ := h a hp
  exact ⟨b,hb,hr.reduce hp,fun B hB J hJ L hL r =>
    arch_input hK hl e ha hL hb (hu B hB J hJ r)⟩

theorem both_of_ordered_models (hi : InverseOrders Ψ)
    (hv : ∀ e : Coordinates K, KaiLinear e)
    (R : Realizes (AnyOrder Ψ)) (hc : Sized R)
    (hk : ∀ (A : BallSupply K) (e : Coordinates K) (m : ℕ), Starts A e (sized_at hc m))
    (hl : Hypothesis K → LowConductor K)
    (hg : Hypothesis K → ∀ e : Coordinates K, FinalComparisons e) :
    Theorem12 K ∧ Theorem11 K := by
  obtain ⟨T,hI,hT⟩ := presented_intervals hi.all
  have hi' : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse (fun j => signals (T j)) t :=
    fun s => ⟨max s 2,le_max_left _ _,hI _ (le_max_right _ _)⟩
  have hb := (hv (integralCoordinates K)).balls
  apply both_of_band_approximation hi' hb (fun e => (hv e).quantitative.counts)
  intro hK e j
  obtain ⟨u,ht⟩ := hT j
  let d := profile R ht
  have hq := (hv e).quantitative_balls
  have hr (A : BallSupply K) := order_rows hi (hv e).quantitative hc (hk A e) ht
  obtain ⟨A,ha,hh⟩ := (hg hK e).input hK (hl hK)
  have ht' : IntegralLetters (T j) := fun b h => ⟨_,hc.integral _ _ (ht b h)⟩
  have md := weighted_model e (T j) d
  have apx := (hr A).cellRows.tower md
  have terminal := md.matched_terminal_of_top apx (hh.top_cells ha ht' d)
  have hmax := cut_matched_maximal md weighted_phases terminal (fun r L δ hL hδ =>
    mesh_bounded hb hq (md.clipped_model r) (apx.reindex r) hL hδ)
  refine ⟨_,?_,md,band_of_range hq hr md,hmax⟩
  apply Set.Subset.trans _ (weighted_source e (profile_ge R ht))
  rintro f ⟨hf,hf'⟩
  refine ⟨hf,?_⟩
  rcases hf' with hzero|⟨c,hc',hc''⟩
  · exact Or.inl hzero
  refine Or.inr ⟨c,hc',?_⟩
  rcases hc'' with hconst|⟨w,hw,q,z,hw'⟩
  · exact Or.inl hconst
  exact Or.inr ⟨w,hw.1,q,z,hw'⟩

end SarnakK.Hecke
