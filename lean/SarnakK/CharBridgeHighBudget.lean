module

public import SarnakK.CharBridgePoleCost
public import SarnakK.CharBridgeRayMode
public import SarnakK.RayBudget

/-! # Summing oscillatory prime errors including the exceptional residue -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

variable {I : Type}

set_option maxHeartbeats 1800000 in
theorem high_budget (H : Hypothesis K) (hc : NormAlternative K)
    {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ A U : ℝ, 0 ≤ A ∧ 0 ≤ U ∧
    ∀ {b : ℕ}, 0 < b → ∀ η : MulChar (labelRing K b) ℂ, ∀ t : ℝ,
    ∀ φ : I → mixedEmbedding.mixedSpace K → ℂ, (∀ i, Angular (φ i)) →
    (∀ i, ∀ r : ℝ, 0 < r → ∀ p : 𝓞 K, p ≠ 0 →
      φ i (r • arch K p) = φ i (arch K p)) →
    (∀ i, ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * φ i (arch K e.val) = 1) →
    ∃ χ : I → HeckeCharacter K, ∃ D : ∀ (i : I) (ψ : ClassChar K),
      Regularized ((idealClassMap K).twist (χ i) ψ),
    (∀ i ψ, MatchesRay b (normMode t (φ i)) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ (n : I → ℕ) (d : ℕ) {B T₀ C X r R L C₀ P Z : ℝ} {T M : I → ℝ},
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
    0 < P → (∀ i, (∀ x, mixedEmbedding.norm x ≠ 0 → φ i x = 1) →
      P ≤ Z * (1 + t^2) * (1 + (n i:ℝ))) →
    ∀ g : PrimeElement K → ℂ, Summable g →
    (∀ x : PrimeElement K, ¬ IsUnit (reduceLabel K b x.val) → g x = 0) →
    (∀ x : PrimeElement K, IsUnit (reduceLabel K b x.val) →
      HasSum (fun i => rayMode η (normMode t (φ i)) (f i) X x) (∑' u : (𝓞 K)ˣ, g (unitTranslate x u))) →
    ‖∑' x, g x‖ ≤ modeBudget A U θ B T₀ C X R L C₀ + 2 * C₀ * (X * L * Z^2 / P^2) := by
  obtain ⟨A,U,hA,hU,h⟩ := (idealClassMap K).smooth_class H hθ
  refine ⟨A,U,hA,hU,?_⟩
  intro b hb η t φ ha hh hu
  choose χ hχ using fun i => realize_character hb η _ ((ha i).normMode t) (fun e => by
    rw [normMode_unit,hu i e])
  choose D hd using fun i => h (χ i)
  refine ⟨χ,D,fun i ψ => (hχ i).1.twist ψ,?_⟩
  intro n d B T₀ C X r R L C₀ P Z T M hB hT₀ hC hX hr hR hL hC₀ hfin hcard
    hT ht hM hm hcut hg f hf hs hbound hcost hP hhigh g hi hz hseries
  obtain ⟨hsum,hbudget⟩ := mode_budget n d f T M (θ := θ) hA hU hB hT₀ hC hX hR hL hC₀
    hfin hcard hT ht hM hm hcost
  have hX' : 0 < X := by linarith
  have hμ := rayMode_expansion χ η (fun i => normMode t (φ i))
    (fun i => (hχ i).2.2) f g hb hX' hcut (fun i x hx => (hs i x hx).1) hz hseries
  have hall := generator_modes χ f (X := X) (R := R) hX' (fun i x hx => (hs i x hx).2)
    g hi hμ
  let e (i : I) := (X * L * Z^2 / P^2) / (1 + (n i:ℝ))^(d+2)
  obtain ⟨he,he'⟩ := sum_by_shells n d e (Z := X * L * Z^2 / P^2) hC₀ (by positivity)
    hfin hcard (fun i => by unfold e; positivity) (fun _ => le_rfl)
  refine le_trans (hall.norm_le_of_bounded (hsum.hasSum.add he.hasSum) ?_) (add_le_add hbudget he')
  intro i
  have h₁ := (hd i hB (hT i) hC hX (hM i) hr hR (hg i) (f i) (hf i) (hs i) (hbound i) 1).2
  have h₂ := normMode_pole_bound hb η t (φ i) (ha i) (hh i) hc (hχ i).2.2
    (idealClassMap K) (D i) hX' hP hr hL (le_add_of_nonneg_right (Nat.cast_nonneg _))
    (hhigh i) (f i) (hf i) (hs i) (hcost i)
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h₁ h₂)

end SarnakK.Hecke