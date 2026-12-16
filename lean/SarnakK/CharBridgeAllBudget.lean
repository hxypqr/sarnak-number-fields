module

public import SarnakK.CharBridgeMainCost
public import SarnakK.CharBridgeAllFibres
public import SarnakK.RayBudget

/-! # Removing bad fibres uniformly in the ray modulus -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

variable {I : Type}

theorem rayMode_full {b : ℕ} (χ : I → HeckeCharacter K) (η : MulChar (labelRing K b) ℂ)
    (φ : I → mixedEmbedding.mixedSpace K → ℂ)
    (hcoeff : ∀ i, ∀ y : 𝓞 K, y ≠ 0 → IsUnit (reduceLabel K b y) →
      coeff (χ i) (Ideal.span {y}) = η (reduceLabel K b y) * φ i (arch K y))
    (f : I → ℝ → ℂ) (g : PrimeElement K → ℂ) {X : ℝ}
    (hg : ∀ x : PrimeElement K, ¬ IsUnit (reduceLabel K b x.val) → g x = 0)
    (hu : ∀ x : PrimeElement K, IsUnit (reduceLabel K b x.val) →
      HasSum (fun i => rayMode η (φ i) (f i) X x) (∑' u : (𝓞 K)ˣ, g (unitTranslate x u)))
    (p : HeightOneSpectrum (𝓞 K)) :
    (∑' i, classTest (χ i) 1 (f i) X p) = generatorSum g p ∨
      (p.asIdeal ∣ Ideal.span {(b:𝓞 K)} ∧ generatorSum g p = 0) := by
  by_cases hp : primeClass K p = 1
  · obtain ⟨a,_,ha⟩ := (primeClass_generator_iff K p).mp hp
    let x : PrimeElement K := ⟨a,by rw [← ha]; exact p.prime⟩
    have he : p = primePlace x := HeightOneSpectrum.ext_iff.mpr ha
    rw [he, generatorSum_units]
    by_cases hx : IsUnit (reduceLabel K b x.val)
    · exact .inl ((hu x hx).congr_fun (fun i =>
        (rayMode_class (hcoeff i) (f i) X x hx).symm)).tsum_eq
    have hzero (u : (𝓞 K)ˣ) : g (unitTranslate x u) = 0 := by
      apply hg
      change ¬ IsUnit (reduceLabel K b (x.val * (u : 𝓞 K)))
      rw [map_mul]
      exact fun h => hx (isUnit_of_dvd_unit (dvd_mul_right _ _) h)
    exact .inr ⟨principal_modulus_divisor x hx,by simp [hzero]⟩
  · exact .inl (by simp [generatorSum_nonprincipal g p hp,classTest,hp])

set_option maxHeartbeats 1800000 in
theorem main_budget_all (H : Hypothesis K) (hc : NormAlternative K)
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
    ∀ (n : I → ℕ) (d : ℕ) {B T₀ C X r R L C₀ : ℝ} {T M : I → ℝ},
    1 ≤ B → 1 ≤ T₀ → 0 ≤ C → 1 ≤ X → 0 < r → 0 < R → 0 ≤ L → 0 ≤ C₀ →
    (∀ k, Set.Finite {i | n i = k}) →
    (∀ k, (Set.ncard {i | n i = k} : ℝ) ≤ C₀ * (1 + (k : ℝ)) ^ d) →
    (∀ i, 1 ≤ T i) → (∀ i, T i ≤ T₀ * (1 + (n i : ℝ))) →
    (∀ i, 0 ≤ M i) → (∀ i, M i ≤ L / (1 + (n i : ℝ)) ^ (d + 5)) →
    (∀ i ψ, DiskGrowth (D i ψ) B (T i) C) →
    ∀ f : I → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (f i)) →
    (∀ i x, f i x ≠ 0 → x ∈ Icc r R) → (∀ i x, 0 < x → ‖f i x‖ ≤ M i) →
    (∀ i, mellinCost (f i) ≤ L / (1 + (n i : ℝ)) ^ (d + 5)) →
    (∀ i j, (∀ x, mixedEmbedding.norm x ≠ 0 → φ i x = 1) →
      (∀ x, mixedEmbedding.norm x ≠ 0 → φ j x = 1) → i = j) →
    ∀ g : PrimeElement K → ℂ, Summable g →
    (∀ x : PrimeElement K, ¬ IsUnit (reduceLabel K b x.val) → g x = 0) →
    (∀ x : PrimeElement K, IsUnit (reduceLabel K b x.val) →
      HasSum (fun i => rayMode η (normMode t (φ i)) (f i) X x) (∑' u : (𝓞 K)ˣ, g (unitTranslate x u))) →
    ∃ z : ℂ, (z ≠ 0 → η = 1 ∧ ∃ i, (∀ x, mixedEmbedding.norm x ≠ 0 → φ i x = 1) ∧
      ‖z‖ ≤ X * (L / (1+(n i:ℝ))^(d+5)) / (1+t^2)^2) ∧
      ‖(∑' x, g x) - z‖ ≤ modeBudget A U θ B T₀ C X R L C₀ +
        2 * C₀ * L * ((dK:ℝ) * Real.log b) := by
  obtain ⟨A,U,hA,hU,h⟩ := (idealClassMap K).smooth_class H hθ
  refine ⟨A,U,hA,hU,?_⟩
  intro b hb η t φ ha hh hu
  choose χ hχ using fun i => realize_character hb η _ ((ha i).normMode t) (fun e => by
    rw [normMode_unit,hu i e])
  choose D hd using fun i => h (χ i)
  refine ⟨χ,D,fun i ψ => (hχ i).1.twist ψ,?_⟩
  intro n d B T₀ C X r R L C₀ T M hB hT₀ hC hX hr hR hL hC₀ hfin hcard
    hT ht hM hm hg f hf hs hbound hcost hunique g hi hz hseries
  obtain ⟨hsum,hbudget⟩ := mode_budget n d f T M (θ := θ) hA hU hB hT₀ hC hX hR hL hC₀
    hfin hcard hT ht hM hm hcost
  have hX' : 0 < X := by linarith
  have hμ := rayMode_full χ η (fun i => normMode t (φ i))
    (fun i => (hχ i).2.2) f g hz hseries
  obtain ⟨w,hall,hw⟩ := generator_modes_full χ f (X := X) (R := R)
    hX' (by positivity : 0 ≤ 2*C₀*L) hb (fun i x hx => (hs i x hx).2)
    (radial_norm_sum n d f M hC₀ hL hfin hcard hm hbound) g hi hμ
  let e (i : I) := classMean 1 (fun ψ => poleMain (D i ψ).pole (scaleWeight X (mellin (f i))))
  have hmode (i : I) :
      (e i ≠ 0 → η = 1 ∧ ∀ x, mixedEmbedding.norm x ≠ 0 → φ i x = 1) ∧
      ‖e i‖ ≤ X * (L / (1+(n i:ℝ))^(d+5)) / (1+t^2)^2 :=
    normMode_main hb η t (φ i) (ha i) (hh i) hc (hχ i).2.2
      (idealClassMap K) (D i) hX' hr hL (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (f i) (hf i) (hs i) (hcost i)
  have hex : ∃ z : ℂ, HasSum e z ∧ (z ≠ 0 → ∃ i, z = e i) := by
    by_cases hn : ∃ i, e i ≠ 0
    · obtain ⟨i,hi⟩ := hn
      refine ⟨e i,hasSum_single (f := e) i ?_,fun _ => ⟨i,rfl⟩⟩
      intro j hj
      by_contra hne
      exact hj (hunique j i ((hmode j).1 hne).2 ((hmode i).1 hi).2)
    · have hzero : e = 0 := funext fun i => by
        by_contra hne
        exact hn ⟨i,hne⟩
      exact ⟨0,hzero.symm ▸ hasSum_zero,fun h => (h rfl).elim⟩
  obtain ⟨z,hz',hres⟩ := hex
  refine ⟨z,?_,?_⟩
  · intro hn
    obtain ⟨i,rfl⟩ := hres hn
    obtain ⟨hη,hφ⟩ := (hmode i).1 hn
    exact ⟨hη,i,hφ,(hmode i).2⟩
  · rw [add_comm _ (2*C₀*L * _)]
    refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans
      (add_le_add hw (le_trans ((hall.sub hz').norm_le_of_bounded hsum.hasSum ?_) hbudget))
    intro i
    exact (hd i hB (hT i) hC hX (hM i) hr hR (hg i) (f i) (hf i) (hs i) (hbound i) 1).2

end SarnakK.Hecke