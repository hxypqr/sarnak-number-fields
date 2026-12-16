module

public import SarnakK.MarkWaveSingleDetection
public import SarnakK.MarkWaveGridImage

/-!
# Detection from a single rational factorization on the positive cube

The subgroup chart is allowed to depend on the trajectory and the Fourier
test. Only the height bounds have to be uniform. Extending membership and
recording the possible embeddings produces the required finite catalogue.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke Interpolation OrdinaryLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K} {s : ℕ}

def ChartDetection (e : Coordinates K) (s : ℕ) : Prop :=
  ∀ u : ℕ → ℕ, TowerBound u → (∀ n, 0 < u n) →
    ∃ t b Q : ℕ → ℕ, TowerBound t ∧ TowerBound b ∧ TowerBound Q ∧
      ∀ n L, t n ≤ L → 0 < L →
      ∀ {G B : Type} [Group G] [Group B] [PseudoMetricSpace G] [IsIsometricSMul Gᵐᵒᵖ G],
      ∀ {S : Bundle K G B} {d k : ℕ} (F : Flag e S (d+1) k s),
        F.Arithmetic → k ≤ u n →
        ∀ g, S.Signal e F.line L (shiftCost k s k) (u n) g →
          ∃ C : RationalChart F (b n), ∃ ε ∈ S.paths, ∃ γ ∈ S.paths,
            (PositiveSmooth e L (Q n) ε ∧ ε 0 = 1) ∧
            PositiveRational e F.space.coord (Q n) γ ∧
            ∀ x, PositiveBox e L x → (ε x)⁻¹ * g x * (γ x)⁻¹ ∈ C.ι.range

theorem ChartDetection.single (h : ChartDetection e s) : SingleDetection e s := by
  intro u hu hu'
  obtain ⟨t,b,Q,ht,hb,hQ,ha⟩ := h u hu hu'
  refine ⟨_,_,Q,ht.maximum (TowerBound.const (s+1)),
    chartEntry_tower (TowerBound.const s) hb,hQ,?_⟩
  intro n L htL hL G B _ _ _ _ S d k F hF hk g hg
  obtain ⟨htL,hL'⟩ := max_le_iff.mp htL
  obtain ⟨C,ε,hε,γ,hγ,hs,hq,hc⟩ := ha n L htL hL F hF hk g hg
  let z : 𝓞 K → G := ε⁻¹*g*γ⁻¹
  have hz : z ∈ S.paths :=
    S.paths.mul_mem (S.paths.mul_mem (S.paths.inv_mem hε) hg.1) (S.paths.inv_mem hγ)
  obtain ⟨f,hf,he⟩ := C.path hF hz (C.image_of_grid hF hL' hz hc)
  refine ⟨_,le_rfl,C.entry hF,ε,hε,γ,hγ,f,hf,hs,hq,?_⟩
  intro x
  rw [he]
  change g x = ε x * ((ε x)⁻¹*g x*(γ x)⁻¹)*γ x
  group

theorem ChartDetection.detections (h : ChartDetection e s) : Detections e s :=
  h.single.detections

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
