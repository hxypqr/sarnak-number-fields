module

public import SarnakK.SmoothResidue
public import SarnakK.ProfileBounds
public import SarnakK.AngularCount

/-!
# A prime element estimate in terms of translation differences

The width of the frequency shells and the required order of
differencing are now fixed by the ambient real dimension. All
regularity hypotheses concern the periodized profile before expansion.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set SarnakK.ColourMatrix
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

def diffOrder (K : Type) [Field K] [NumberField K] : ℕ :=
  Module.finrank ℝ (mixedEmbedding.mixedSpace K) + 5

theorem profile_estimate (H : Hypothesis K) (hc : NormAlternative K)
    {θ r R : ℝ} (hθ : 1 / 2 < θ) (hr : 0 < r) (hR : 0 < R) :
    ∃ A U C₀ D₀ : ℝ, 0 ≤ A ∧ 0 ≤ U ∧ 0 ≤ C₀ ∧ 1 ≤ D₀ ∧
    ∀ {b : ℕ}, 0 < b → ∀ η : MulChar (labelRing K b) ℂ, η ≠ 1 →
    ∃ τ : ↥(normOne K) →ₜ* Circle, ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    (∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * (τ (normUnits K e) : ℂ) = 1) ∧
    (∀ i ψ, MatchesRay b (angularFamily τ i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T₀ C Q L : ℝ}, 1 ≤ B → 1 ≤ T₀ → 0 ≤ C → 1 ≤ Q → 0 ≤ L →
    (b : ℝ) ^ Module.finrank ℚ K < r * Q ^ Module.finrank ℚ K →
    (∀ i ψ, DiskGrowth (D i ψ) B (T₀ * (1 + (angHeight i : ℝ))) C) →
    ∀ (W : C(V, ℂ)) (hW : HasCompactSupport W),
    (∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) →
    ContDiff ℝ ∞ (radialProfile τ W hW) →
    translationBound (radialProfile τ W hW) (diffOrder K) L →
    translationBound (CompactFourier.radialMap^[4] (radialProfile τ W hW)) (diffOrder K) L →
    ‖∑' p, primeWeight η W Q p‖ ≤
      modeBudget A U θ B T₀ C (Q ^ Module.finrank ℚ K) R (D₀ * L) C₀ := by
  letI : MeasurableSpace (AngQuot K) := borel _
  letI : BorelSpace (AngQuot K) := ⟨rfl⟩
  let μ : Measure (AngQuot K) := Measure.haarMeasure ⊤
  letI : IsProbabilityMeasure μ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (AngQuot K)))⟩
  letI : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  obtain ⟨A,U,hA,hU,h⟩ := smooth_residue μ H hc hθ
  obtain ⟨C₀,hC₀,hfin,hcard⟩ := angHeight_count μ
  obtain ⟨D₀,hD₀,hd⟩ := profile_bound μ (R := R) hr (diffOrder K)
  refine ⟨A,U,C₀,D₀,hA,hU,hC₀,hD₀,?_⟩
  intro b hb η hη
  obtain ⟨τ,χ,D,hτ,hray,he⟩ := h hb η hη
  refine ⟨τ,χ,D,hτ,hray,?_⟩
  intro B T₀ C Q L hB hT₀ hC hQ hL hcut hg W hW hs hf ht ht4
  obtain ⟨hi,hm,hm'⟩ := hd τ W hW hs L hL hf ht ht4
  exact he angHeight (Module.finrank ℝ V) (T := fun i => T₀ * (1 + (angHeight i : ℝ)))
    hB hT₀ hC hQ hr hR (mul_nonneg (zero_le_one.trans hD₀) hL) hC₀ hfin hcard
    (fun _ => one_le_mul_of_one_le_of_one_le hT₀ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    (fun _ => le_rfl) hcut hg W hW hs hi hm hm'

end SarnakK.Hecke
