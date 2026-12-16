module

public import SarnakK.TowerConclusion
public import SarnakK.RaisingBridgeDeletion
public import SarnakK.TowerLetters
public import SarnakK.RowSignKai
public import SarnakK.MarkWaveWeighted

/-!
# Both numbered statements from the graph and row estimates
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

theorem maximal_of_no_dense (hm : MitsuiEstimate K)
    (model : CutModel e S) (hp : PhaseStable S) (ha : ThinBall A)
    (rows : RangeRows A e S) (h : TowerNoDense A e S) :
    MaximalTestDecay e (clipped S) := by
  have apx := rows.cellRows.tower model
  have terminal := model.matched_terminal_of_top apx (model.tower_top_of_no_dense ha h)
  exact cut_matched_maximal model hp terminal fun r L δ hL hδ =>
    mesh_bounded hm.balls hm.quantitative (model.clipped_model r) (apx.reindex r) hL hδ

theorem both_of_presented_rows (hi : QuantitativeInverseWhere Ψ) (hm : MitsuiEstimate K)
    (hv : ∀ e : Coordinates K, QuantitativeKai e)
    (R : Realizes Ψ)
    (h : Hypothesis K → ∀ e : Coordinates K, ∀ T : Finset Letter, ∀ u, ∀ hT : Presented Ψ T u,
      (∀ A : BallSupply K, RangeRows A e (weightedWaves e T (profile R hT))) ∧
      ∃ A : BallSupply K, ThinBall A ∧ TowerNoDense A e (weightedWaves e T (profile R hT))) :
    Theorem12 K ∧ Theorem11 K := by
  obtain ⟨T,hI,hT⟩ := presented_intervals hi
  have hi' : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse (fun j => signals (T j)) t :=
    fun s => ⟨max s 2,le_max_left _ _,hI _ (le_max_right _ _)⟩
  apply both_of_band_approximation hi' hm.balls (fun e => (hv e).counts)
  intro hK e j
  obtain ⟨u,ht⟩ := hT j
  obtain ⟨hr,A,ha,hg⟩ := h hK e (T j) u ht
  have md := weighted_model e (T j) (profile R ht)
  refine ⟨_,?_,md,band_of_range hm.quantitative hr md,
    maximal_of_no_dense hm md weighted_phases ha (hr A) hg⟩
  apply Set.Subset.trans _ (weighted_source e (profile_ge R ht))
  rintro f ⟨hf,hf'⟩
  refine ⟨hf,?_⟩
  rcases hf' with hzero|⟨c,hc,hc'⟩
  · exact Or.inl hzero
  refine Or.inr ⟨c,hc,?_⟩
  rcases hc' with hconst|⟨w,hw,q,z,hw'⟩
  · exact Or.inl hconst
  exact Or.inr ⟨w,hw.1,q,z,hw'⟩

end SarnakK.Hecke
