module

public import SarnakK.KaiKBand
public import SarnakK.TowerPacketConclusion

/-!
# A single coordinate tower

The transport, band approximation and recovery use the same basis
throughout. They require only cube correlations of the prime weights and
the uniform logarithmically weighted prime-ball estimate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
open Malcev MarkWave WeightedDescent.Harmonic
open MarkWave.Lifting MarkWave.Lifting.Bundle.Flag
local notation "V" => NumberField.mixedEmbedding.mixedSpace K

theorem NestedWindows.final_of_log (h : NestedWindows e) (hw : UniformBallLog K)
    (hK : Hypothesis K) (hc : NormAlternative K) (hg : ConductorEstimate K) :
    FinalComparisons e := by
  obtain ⟨U,_⟩ := hw.balls.supply (U := Set.univ) Filter.univ_mem
  obtain ⟨B,hin⟩ := hw.balls.supply (ball_mem_nhds (1:V) (half_pos U.pos))
  obtain ⟨A,hA,ht⟩ := PrimeTransfer.thin_ball B hw.balls
  have hwin := h U A ((ball_subset_ball hA.le).trans hin) ht
  exact (regular_comparisons_of_windows hK hc hg ht hwin).final

theorem both_of_one_orders {Ψ : ℕ → Presentation → ℕ → Prop}
    (hi : InverseOrders Ψ) (hv : QuantitativeKai e) (hw : UniformBallLog K)
    (R : Realizes (AnyOrder Ψ)) (hc : Sized R) (ho : BoundedOrders R)
    (hd : ∀ s : ℕ, Detections e (s^2))
    (hg : Hypothesis K → LowConductor K ∧ FinalComparisons e) :
    Theorem12 K ∧ Theorem11 K := by
  have hk (A : BallSupply K) (m : ℕ) : Starts A e (sized_at hc m) := by
    obtain ⟨s,hs⟩ := ho m
    have hrec := Transport.Recurrence.scalar_of_quantitative hv A (s^2)
    have hp := projected_of_planes hrec (admits_planes A e (s^2))
    exact hs.starts_of_proper (sized_at hc m) (proper_of_transport (hd s) hp)
  obtain ⟨T,hI,hT⟩ := presented_intervals hi.all
  have hi' : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse (fun j => signals (T j)) t :=
    fun s => ⟨max s 2,le_max_left _ _,hI _ (le_max_right _ _)⟩
  apply both_of_one_band hi' hw.balls hv.counts
  intro hK j
  obtain ⟨u,ht⟩ := hT j
  let d := profile R ht
  have hr (A : BallSupply K) := order_rows hi hv hc (hk A) ht
  obtain ⟨hl,hf⟩ := hg hK
  obtain ⟨A,ha,hh⟩ := hf.input hK hl
  have ht' : IntegralLetters (T j) := fun b h => ⟨_,hc.integral _ _ (ht b h)⟩
  have md := weighted_model e (T j) d
  have apx := (hr A).cellRows.tower md
  have terminal := md.matched_terminal_of_top apx (hh.top_cells ha ht' d)
  have hmax := cut_matched_maximal md weighted_phases terminal (fun r L δ hL hδ =>
    mesh_bounded hw.balls hw.quantitative_balls (md.clipped_model r) (apx.reindex r) hL hδ)
  refine ⟨_,?_,md,band_of_range hw.quantitative_balls hr md,hmax⟩
  apply Set.Subset.trans _ (weighted_source e (profile_ge R ht))
  rintro f ⟨hf₁,hf₂⟩
  refine ⟨hf₁,?_⟩
  rcases hf₂ with hzero|⟨c,hc',hc''⟩
  · exact Or.inl hzero
  refine Or.inr ⟨c,hc',?_⟩
  rcases hc'' with hconst|⟨w,hw',q,z,hz⟩
  · exact Or.inl hconst
  exact Or.inr ⟨w,hw'.1,q,z,hz⟩

theorem both_of_one_tower (hi : CoordinateInverse) (hv : QuantitativeKai e)
    (hw : UniformBallLog K) (hd : ∀ s : ℕ, CentralEstimate e (s^2))
    (hn : CompletedHecke K) (hg : Hypothesis K → NestedWindows e) :
    Theorem12 K ∧ Theorem11 K := by
  obtain ⟨Ψ,hi',R,hc,ho⟩ := hi.reduction
  refine both_of_one_orders hi' hv hw R hc ho (fun s => (hd s).detections) ?_
  intro hK
  have hl := hn.conductor hK
  exact ⟨hl.broad.low,(hg hK).final_of_log hw hK (hn.equation hK).alternative hl⟩

end SarnakK.Hecke
