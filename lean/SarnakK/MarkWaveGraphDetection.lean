module

public import SarnakK.MarkWaveChartDetection
public import SarnakK.MarkWaveGraphEntry

/-!
# Uniform detection from a central-line-free polynomial graph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke Interpolation OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s : ℕ}

def GraphDetection (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ t b Q : ℕ → ℕ, TowerBound t ∧ TowerBound b ∧ TowerBound Q ∧
      ∀ n L, t n ≤ L → 0 < L →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
      ∀ {S : Bundle K G B} {d k : ℕ} (F : Flag e S (d+1) k s),
        F.Arithmetic → k ≤ u n →
        ∀ g, S.Signal e F.line L (shiftCost k s k) (u n) g →
          ∃ C : SubgroupGraph F (b n), ∃ ε ∈ S.paths, ∃ γ ∈ S.paths,
            (PositiveSmooth e L (Q n) ε ∧ ε 0 = 1) ∧
            PositiveRational e F.space.coord (Q n) γ ∧
            ∀ x, PositiveBox e L x → (ε x)⁻¹ * g x * (γ x)⁻¹ ∈ C.ι.range

theorem GraphDetection.charts (h : GraphDetection e s) : ChartDetection e s := by
  intro u hu hu'
  obtain ⟨t,b,Q,ht,hb,hQ,ha⟩ := h u hu hu'
  refine ⟨t,_,Q,ht,graphCost_tower (TowerBound.const s) hu hb,hQ,?_⟩
  intro n L htL hL G B _ _ _ _ S d k F hF hk g hg
  obtain ⟨C,ε,hε,γ,hγ,hs,hq,hc⟩ := ha n L htL hL F hF hk g hg
  exact ⟨C.chart hF hk,ε,hε,γ,hγ,hs,hq,hc⟩

theorem GraphDetection.detections (h : GraphDetection e s) : Detections e s :=
  h.charts.detections

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
