module

public import SarnakK.ModeBudget
public import SarnakK.RayEstimate

/-!
# A ray estimate with the angular errors summed

The same shell count and coefficient decay control both the absolute
sum of the radial coefficients at any positive argument and the total
error of the shifted prime sums. The latter retains the logarithm of
the base conductor and height, independently of the mode index.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

section Radial
variable {I : Type*}

theorem radial_norm_sum (n : I → ℕ) (d : ℕ) (f : I → ℝ → ℂ) (M : I → ℝ)
    {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hfin : ∀ k, Set.Finite {i | n i = k})
    (hcard : ∀ k, (Set.ncard {i | n i = k} : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d)
    (hm : ∀ i, M i ≤ L / (1 + (n i : ℝ)) ^ (d + 5))
    (hbound : ∀ i x, 0 < x → ‖f i x‖ ≤ M i) (y : ℝ) (hy : 0 < y) :
    Summable (fun i => ‖f i y‖) ∧ (∑' i, ‖f i y‖) ≤ 2 * C₀ * L := by
  refine sum_by_shells n d (fun i => ‖f i y‖) hC₀ hL hfin hcard (fun _ => norm_nonneg _) ?_
  intro i
  have hx : 1 ≤ 1 + (n i : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
  exact ((hbound i y hy).trans (hm i)).trans
    (div_le_div_of_nonneg_left hL (by positivity) (pow_le_pow_right₀ hx (by omega)))

theorem radial_summable (n : I → ℕ) (d : ℕ) (f : I → ℝ → ℂ) (M : I → ℝ)
    {C₀ L : ℝ} (hC₀ : 0 ≤ C₀) (hL : 0 ≤ L)
    (hfin : ∀ k, Set.Finite {i | n i = k})
    (hcard : ∀ k, (Set.ncard {i | n i = k} : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d)
    (hm : ∀ i, M i ≤ L / (1 + (n i : ℝ)) ^ (d + 5))
    (hbound : ∀ i x, 0 < x → ‖f i x‖ ≤ M i) (y : ℝ) (hy : 0 < y) :
    Summable (fun i => f i y) :=
  Summable.of_norm (radial_norm_sum n d f M hC₀ hL hfin hcard hm hbound y hy).1

end Radial

variable {K I : Type} [Field K] [NumberField K]

theorem ray_budget (H : Hypothesis K) (hc : NormAlternative K)
    {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ A U : ℝ, 0 ≤ A ∧ 0 ≤ U ∧
    ∀ {b : ℕ}, 0 < b → ∀ η : MulChar (labelRing K b) ℂ, η ≠ 1 →
    ∀ φ : I → mixedEmbedding.mixedSpace K → ℂ, (∀ i, Angular (φ i)) →
    (∀ i, ∀ r : ℝ, 0 < r → ∀ p : 𝓞 K, p ≠ 0 →
      φ i (r • arch K p) = φ i (arch K p)) →
    (∀ i, ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * φ i (arch K e.val) = 1) →
    ∃ χ : I → HeckeCharacter K, ∃ D : ∀ (i : I) (ψ : ClassChar K),
      Regularized ((idealClassMap K).twist (χ i) ψ),
    (∀ i, ∀ x : 𝓞 K, x ≠ 0 → IsUnit (reduceLabel K b x) →
      coeff (χ i) (Ideal.span {x}) = η (reduceLabel K b x) * φ i (arch K x)) ∧
    (∀ i ψ, MatchesRay b (φ i) ((idealClassMap K).twist (χ i) ψ)) ∧
    (∀ i, ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K),
      (b : 𝓞 K) ∉ v.asIdeal → IsUnramifiedAt (χ i) v) ∧
    ∀ (n : I → ℕ) (d : ℕ) {B T₀ C X r R L C₀ : ℝ} {T M : I → ℝ},
    1 ≤ B → 1 ≤ T₀ → 0 ≤ C → 1 ≤ X → 0 < r → 0 < R → 0 ≤ L → 0 ≤ C₀ →
    (∀ k, Set.Finite {i | n i = k}) →
    (∀ k, (Set.ncard {i | n i = k} : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d) →
    (∀ i, 1 ≤ T i) → (∀ i, T i ≤ T₀ * (1 + (n i : ℝ))) →
    (∀ i, 0 ≤ M i) → (∀ i, M i ≤ L / (1 + (n i : ℝ)) ^ (d + 5)) →
    (b : ℝ) ^ Module.finrank ℚ K < r * X →
    (∀ i ψ, DiskGrowth (D i ψ) B (T i) C) →
    ∀ f : I → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (f i)) →
    (∀ i x, f i x ≠ 0 → x ∈ Icc r R) → (∀ i x, 0 < x → ‖f i x‖ ≤ M i) →
    (∀ i, mellinCost (f i) ≤ L / (1 + (n i : ℝ)) ^ (d + 5)) →
    ∀ g : PrimeElement K → ℂ, Summable g →
    (∀ x : PrimeElement K, ¬ IsUnit (reduceLabel K b x.val) → g x = 0) →
    (∀ x : PrimeElement K, IsUnit (reduceLabel K b x.val) →
      HasSum (fun i => rayMode η (φ i) (f i) X x) (∑' u : (𝓞 K)ˣ, g (unitTranslate x u))) →
    ‖∑' x, g x‖ ≤ modeBudget A U θ B T₀ C X R L C₀ := by
  obtain ⟨A,U,hA,hU,h⟩ := ray_estimate (I := I) H hc hθ
  refine ⟨A,U,hA,hU,?_⟩
  intro b hb η hη φ ha hhom hcompat
  obtain ⟨χ,D,hcoeff,hray,hu,he⟩ := h hb η hη φ ha hhom hcompat
  refine ⟨χ,D,hcoeff,hray,hu,?_⟩
  intro n d B T₀ C X r R L C₀ T M hB hT₀ hC hX hr hR hL hC₀ hfin hcard hT ht hM hm
    hcut hDisk f hf hs hbound hMellin g hg hz hseries
  obtain ⟨hsum,hbudget⟩ := mode_budget n d f T M (θ := θ) hA hU hB hT₀ hC hX hR hL hC₀
    hfin hcard hT ht hM hm hMellin
  exact (he (B := fun _ => B) (C := fun _ => C) (T := T) (M := M)
    (fun _ => hB) hT (fun _ => hC) hX hM hr hR hcut hDisk f hf hs hbound g hg hz hseries
    _ hsum.hasSum).trans hbudget

end SarnakK.Hecke
