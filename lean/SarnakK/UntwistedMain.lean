module

public import SarnakK.PrincipalModes
public import SarnakK.UnitMain
public import SarnakK.PrimeExpansion
public import SarnakK.RayBudget
public import SarnakK.RadialSupport
public import SarnakK.ProfileEstimate

/-!
# Untwisted prime generators with their constant Fourier mode

The modulus is one. The constant angular character has the trivial
Hecke extension, and every other angular mode has zero main term.
The remaining Mellin mass is the integral of the constant Fourier
coefficient of the periodized weight, with the class number in the
denominator. The disk growth and profile estimates are explicit inputs.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem untwisted_weight (W : C(V, ℂ)) (Q : ℝ) (p : PrimeElement K) :
    primeWeight (1 : MulChar (labelRing K 1) ℂ) W Q p =
      (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * W (Q⁻¹ • arch K p.val) := by
  rw [primeWeight, one_residue, mul_one]

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem untwisted_main (H : Hypothesis K) (hc : NormAlternative K)
    {θ r R : ℝ} (hθ : 1 / 2 < θ) (hr : 0 < r) (hR : 0 < R) :
    ∃ A U C₀ D₀ : ℝ, 0 ≤ A ∧ 0 ≤ U ∧ 0 ≤ C₀ ∧ 1 ≤ D₀ ∧
    ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    χ 1 = 1 ∧
    (∀ i ψ, MatchesRay 1 (angularFamily 1 i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T₀ C Q L : ℝ}, 1 ≤ B → 1 ≤ T₀ → 0 ≤ C → 1 ≤ Q → 0 ≤ L →
    1 < r * Q ^ Module.finrank ℚ K →
    (∀ i ψ, DiskGrowth (D i ψ) B (T₀ * (1 + (angHeight i : ℝ))) C) →
    ∀ (W : C(V, ℂ)) (hW : HasCompactSupport W),
    (∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) →
    ContDiff ℝ ∞ (radialProfile 1 W hW) →
    translationBound (radialProfile 1 W hW) (diffOrder K) L →
    translationBound (CompactFourier.radialMap^[4] (radialProfile 1 W hW)) (diffOrder K) L →
    ‖(∑' p : PrimeElement K,
        (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * W (Q⁻¹ • arch K p.val)) -
      ((Q ^ Module.finrank ℚ K : ℝ) : ℂ) * mellin (radialCoeff μ 1 W hW 1) 1 /
        (Fintype.card (ClassGroup (𝓞 K)) : ℂ)‖ ≤
      modeBudget A U θ B T₀ C (Q ^ Module.finrank ℚ K) R (D₀ * L) C₀ := by
  obtain ⟨A,U,hA,hU,h⟩ := generator_estimate_main (I := AngMode K) H hc hθ
  obtain ⟨C₀,hC₀,hfin,hcard⟩ := angHeight_count μ
  obtain ⟨D₀,hD₀,hd⟩ := profile_bound μ (R := R) hr (diffOrder K)
  obtain ⟨χ,P,hres,hang,hray,hχ,hne⟩ := principal_modes K
  obtain ⟨D,hmain⟩ := h χ
  refine ⟨A,U,C₀,D₀,hA,hU,hC₀,hD₀,χ,D,hχ,fun i ψ => (hray i).twist ψ,?_⟩
  intro B T₀ C Q L hB hT₀ hC hQ hL hcut hg W hW hs hf ht ht4
  obtain ⟨hi,hm,hm'⟩ := hd 1 W hW hs L hL hf ht ht4
  let X := Q ^ Module.finrank ℚ K
  let d := Module.finrank ℝ V
  let f := radialCoeff μ 1 W hW
  let T (i : AngMode K) := T₀ * (1 + (angHeight i : ℝ))
  let M (i : AngMode K) := D₀ * L / (1 + (angHeight i : ℝ)) ^ (d + 5)
  have hq := zero_lt_one.trans_le hQ
  have hX : 1 ≤ X := one_le_pow₀ hQ
  have hT (i : AngMode K) : 1 ≤ T i :=
    one_le_mul_of_one_le_of_one_le hT₀ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have hL' : 0 ≤ D₀ * L := mul_nonneg (zero_le_one.trans hD₀) hL
  have hM (i : AngMode K) : 0 ≤ M i := div_nonneg hL' (by positivity)
  have hsum := radial_summable angHeight d f M hC₀ hL' hfin hcard (fun _ => le_rfl) hm
  obtain ⟨he,hbudget⟩ := mode_budget angHeight d f T M (θ := θ)
    hA hU hB hT₀ hC hX hR hL' hC₀ hfin hcard hT (fun _ => le_rfl) hM (fun _ => le_rfl) hm'
  have hu (p : PrimeElement K) :
      HasSum (fun i => unitMode (P i) (f i) X p)
        (∑' e : (𝓞 K)ˣ, primeWeight (1 : MulChar (labelRing K 1) ℂ) W Q (unitTranslate p e)) := by
    refine (prime_expansion μ (one_compatible (K := K)) W hW hq hsum p).congr_fun fun i => ?_
    unfold rayMode unitMode
    rw [hres i,hang i] <;> rfl
  have hcut' : ((1 : ℕ) : ℝ) ^ Module.finrank ℚ K < r * X := by
    simpa only [Nat.cast_one, one_pow] using hcut
  have hz := hmain P (B := fun _ => B) (T := T) (C := fun _ => C) (M := M)
    (fun _ => hB) hT (fun _ => hC) hX hM hr hR hg f hi
    (radialCoeff_support μ 1 W hW hs) hm (primeWeight (1 : MulChar (labelRing K 1) ℂ) W Q)
    (primeWeight_summable _ W hW hq) Nat.zero_lt_one hcut'
    (fun p hp => (hp (one_residue_unit p.val)).elim)
    (fun p _ => hu p) _ he.hasSum 1 hχ hne
  rw [funext (untwisted_weight W Q)] at hz
  exact hz.trans hbudget

end SarnakK.Hecke
