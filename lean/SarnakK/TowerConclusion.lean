module

public import SarnakK.TowerAssembly
public import SarnakK.TowerBand

/-!
# Both numbered statements from two estimates for a common dictionary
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

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {A : BallSupply K}


open MarkWave WeightedDescent.Harmonic

theorem both_of_range_rows {W : ℕ → Set (ℤ → ℂ)}
    (hi : ∀ s : ℕ, ∃ t ≥ s, IntervalInverse W t)
    (hm : MitsuiEstimate K)
    (hv : ∀ e : Coordinates K, ∀ m, 2 ≤ m → CentredCounts e m)
    (h : Hypothesis K → ∀ e : Coordinates K, ∀ r : ℕ, ∃ S : Set (𝓞 K → ℂ),
      sourceWaves K (W r) ⊆ S ∧ CutModel e S ∧ PhaseStable S ∧
      (∀ U : BallSupply K, RangeRows U e S) ∧
      ∃ A : BallSupply K, ThinBall A ∧ TowerSmoothMarkedDecay A e S) :
    Theorem12 K ∧ Theorem11 K := by
  apply both_of_tower_estimates hi hm hv
  intro hK e r
  obtain ⟨S,hS,model,hp,hrows,A,ha,hs⟩ := h hK e r
  refine ⟨S,?_,model,hp,band_of_range hm.quantitative hrows model,A,ha,
    (hrows A).cellRows.tower model,hs⟩
  rintro f ⟨hf,hf'⟩
  apply hS
  refine ⟨hf,?_⟩
  rcases hf' with hzero|⟨c,hc,hc'⟩
  · exact Or.inl hzero
  refine Or.inr ⟨c,hc,?_⟩
  rcases hc' with hconst|⟨w,hw,q,z,hw'⟩
  · exact Or.inl hconst
  exact Or.inr ⟨w,hw.1,q,z,hw'⟩

end SarnakK.Hecke
