module

public import SarnakK.RowSignLayout
public import SarnakK.RowSignShift

/-!
# All three marked comparisons share one Gram placement
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter Topology PrimeTransfer OrdinaryLaw Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {P d k : ℕ} {L b C : ℝ}
    {S : Set (𝓞 K → ℂ)}
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 3000000 in
theorem cut_gram (model : CutModel e S) (hr : RealWords S)
    (Q U : BallSupply K) (k : ℕ) (hL : 1 < L) :
    ∃ d : ℕ, ∃ b : ℝ, 0 < b ∧ ∀ᶠ P : ℕ in atTop, ∃ Z : GramBoxes e P d,
    ∀ D : ℕ, ∀ V : ∀ a, AuxiliaryBands ↥(candidateRange D P) (2^Z.m a) (Q.T P),
    (∀ a i, (V a).P i = U.T (2^(i.val - gramShift P a))) →
    ∀ᶠ X : ℝ in atTop, ∃ Ω₀ : Finset (𝓞 K), ∀ Ω : Finset (𝓞 K), Ω₀ ⊆ Ω →
    ∃ W : Z.Placement (Q.T P) X b ↥Ω,
    ∀ i : ↥(candidateRange D P), ∀ {B c : ℝ}, B ≤ c →
      let Y := (P:ℝ)*X / (paddedSide P:ℝ)
      let H := 2^bandIndex P * paddedSide P
      let F := fun t => W.families V t i
      GramAtoms Ω (Q.T P) (U.T (2^i.val)) (cutMesh e S k L Y (paddedSide P)) B c F ∧
      GramAtoms Ω (Q.T P) (U.T (2^(i.val-bandIndex P))) (cutMesh e S k L Y (paddedSide P)) B c F ∧
      GramAtoms Ω (Q.T P) (U.T (2^i.val)) (cutMesh e S k L Y H) B c F := by
  obtain ⟨d,hn⟩ := tube_names model k
  obtain ⟨C,hC,hgrid⟩ := annulus_grid e hL
  obtain ⟨V₀⟩ := domain_exists e hL
  obtain ⟨b,hb,hcap⟩ := V₀.cap C hC
  refine ⟨d,b,hb,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),gram_levels,hn] with P hp hm hN
  let N := fun a => (hN _ (hm a).2).some
  let Y := fun X : ℝ => (P:ℝ)*X / (paddedSide P:ℝ)
  let Z := cutBoxes model V₀ (gramLevel P) (fun a => (hm a).1) Y (gram_clock hp) N
  refine ⟨Z,?_⟩
  intro D V hv
  have hl := cut_layouts model V₀ (gramLevel P) (fun a => (hm a).1) Y (gram_clock hp) N hp hcap hgrid
  filter_upwards [hl] with X hx
  obtain ⟨Ω₀,h⟩ := hx
  refine ⟨Ω₀,fun Ω hΩ => ?_⟩
  obtain ⟨w,hw⟩ := h Ω hΩ
  refine ⟨w.placement (Q.T P),fun i B c hc => ?_⟩
  have h₁ (a : Fin 4) := w.gram V i hc (hv a i).symm
    (mesh_real (cut_real hr k _ e)) (hw a)
  refine ⟨h₁ 0,h₁ 1,?_⟩
  have h₂ := h₁ 2
  rw [gram_top] at h₂
  exact h₂

end SarnakK.WeightedDescent.Harmonic
