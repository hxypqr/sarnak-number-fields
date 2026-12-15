module

public import SarnakK.RadialSupport
public import SarnakK.RayBudget

/-!
# The nontrivial residue estimate for a compactly supported weight

This specializes the mode estimate to a single function on the mixed
archimedean algebra. The resulting sum is over all prime generators.
Neither an expansion identity nor convergence of the total error
is an input. The disk bounds and quantitative Fourier estimates are
explicit hypotheses.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
    [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem smooth_residue (H : Hypothesis K) (hc : NormAlternative K)
    {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ A U : ℝ, 0 ≤ A ∧ 0 ≤ U ∧
    ∀ {b : ℕ}, 0 < b → ∀ η : MulChar (labelRing K b) ℂ, η ≠ 1 →
    ∃ τ : ↥(normOne K) →ₜ* Circle, ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    (∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * (τ (normUnits K e) : ℂ) = 1) ∧
    (∀ i ψ, MatchesRay b (angularFamily τ i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ (n : AngMode K → ℕ) (d : ℕ) {B T₀ C Q r R L C₀ : ℝ} {T : AngMode K → ℝ},
    1 ≤ B → 1 ≤ T₀ → 0 ≤ C → 1 ≤ Q → 0 < r → 0 < R → 0 ≤ L → 0 ≤ C₀ →
    (∀ k, Set.Finite {i | n i = k}) →
    (∀ k, (Set.ncard {i | n i = k} : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d) →
    (∀ i, 1 ≤ T i) → (∀ i, T i ≤ T₀ * (1 + (n i : ℝ))) →
    (b : ℝ) ^ Module.finrank ℚ K < r * Q ^ Module.finrank ℚ K →
    (∀ i ψ, DiskGrowth (D i ψ) B (T i) C) →
    ∀ (W : C(mixedEmbedding.mixedSpace K, ℂ)) (hW : HasCompactSupport W),
    (∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) →
    (∀ i, ContDiff ℝ ∞ (radialCoeff μ τ W hW i)) →
    (∀ i x, 0 < x → ‖radialCoeff μ τ W hW i x‖ ≤ L / (1 + (n i : ℝ)) ^ (d + 5)) →
    (∀ i, mellinCost (radialCoeff μ τ W hW i) ≤ L / (1 + (n i : ℝ)) ^ (d + 5)) →
    ‖∑' p, primeWeight η W Q p‖ ≤
      modeBudget A U θ B T₀ C (Q ^ Module.finrank ℚ K) R L C₀ := by
  obtain ⟨A,U,hA,hU,h⟩ := ray_budget (I := AngMode K) H hc hθ
  refine ⟨A,U,hA,hU,?_⟩
  intro b hb η hη
  obtain ⟨τ,hτ⟩ := unit_twist hb η
  have hhom (i : AngMode K) (t : ℝ) (ht : 0 < t) (p : 𝓞 K) (_ : p ≠ 0) :
      angularFamily τ i (t • arch K p) = angularFamily τ i (arch K p) := by
    simp only [angularFamily,angularLift,direction_smul ht]
  obtain ⟨χ,D,_,hray,_,he⟩ := h hb η hη (angularFamily τ)
    (fun i => angularLift_angular _) hhom (angularFamily_compatible hτ)
  refine ⟨τ,χ,D,hτ,hray,?_⟩
  intro n d B T₀ C Q r R L C₀ T hB hT₀ hC hQ hr hR hL hC₀ hfin hcard hT ht
    hcut hg W hW hs hf hm hMellin
  let M (i : AngMode K) := L / (1 + (n i : ℝ)) ^ (d + 5)
  have hq := zero_lt_one.trans_le hQ
  have hM (i : AngMode K) : 0 ≤ M i := by unfold M; positivity
  have hi := radial_summable n d (radialCoeff μ τ W hW) M hC₀ hL hfin hcard
    (fun _ => le_rfl) hm
  refine he n d (M := M) hB hT₀ hC (one_le_pow₀ hQ) hr hR hL hC₀ hfin hcard hT ht
    hM (fun _ => le_rfl) hcut hg (radialCoeff μ τ W hW) hf
    (radialCoeff_support μ τ W hW hs) hm hMellin (primeWeight η W Q)
    (primeWeight_summable η W hW hq) ?_ (fun p _ => prime_expansion μ hτ W hW hq hi p)
  intro p hp
  rw [primeWeight,η.map_nonunit hp,mul_zero,zero_mul]

end SarnakK.Hecke
