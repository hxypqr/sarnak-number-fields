module

public import SarnakK.TowerKernelConclusion
public import SarnakK.CornerCompatible
public import SarnakK.RowSignApplication

/-!
# Two remaining internal estimates for integral models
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

theorem integral_rows (hi : QuantitativeInverseWhere Ψ)
    (hc : ∀ p v h, IntegralModel (R p v h))
    (hv : QuantitativeKai e) (hk : ProductKernel A e R) (hT : Presented Ψ T u) :
    RangeRows A e (weightedWaves e T (profile R hT)) :=
  presented_rows hi (fun p v h => laws_of_integral (hc p v h)) hv hk hT

theorem both_of_integral_models (hi : QuantitativeInverseWhere Ψ)
    (hv : ∀ e : Coordinates K, KaiLinear e)
    (hb : MitsuiBalls K) (hq : QuantitativeBalls K)
    (R : Realizes Ψ) (hc : ∀ p v h, IntegralModel (R p v h))
    (hk : ∀ (A : BallSupply K) (e : Coordinates K), ProductKernel A e R)
    (hg : Hypothesis K → ∀ e : Coordinates K, ∀ T : Finset Letter, IntegralLetters T →
      ∀ d : Grades, ∃ A : BallSupply K, ThinBall A ∧ TowerNoDense A e (weightedWaves e T d)) :
    Theorem12 K ∧ Theorem11 K := by
  obtain ⟨T,hI,hT⟩ := presented_intervals hi
  have hi' : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse (fun j => signals (T j)) t :=
    fun s => ⟨max s 2,le_max_left _ _,hI _ (le_max_right _ _)⟩
  apply both_of_band_approximation hi' hb (fun e => (hv e).quantitative.counts)
  intro hK e j
  obtain ⟨u,ht⟩ := hT j
  let d := profile R ht
  have hr (A : BallSupply K) := integral_rows hi hc (hv e).quantitative (hk A e) ht
  obtain ⟨A,ha,hg'⟩ := hg hK e (T j) (fun b h => ⟨_,hc _ _ (ht b h)⟩) d
  have md := weighted_model e (T j) d
  have apx := (hr A).cellRows.tower md
  have terminal := md.matched_terminal_of_top apx (md.tower_top_of_no_dense ha hg')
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
