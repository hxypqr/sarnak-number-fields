module

public import SarnakK.GeneratorSum
public import SarnakK.ClassPrimeEstimate

/-!
# Cancellation after summing angular modes

A common nontrivial finite character, or nontrivial angular character
on every mode, eliminates every main term. The analytic data that still
have to be supplied are the per-ideal Fourier expansion, its total error
budget and the disk bounds. No interchange of a conditionally convergent
double series is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set
open scoped Classical ContDiff

variable {K I : Type} [Field K] [NumberField K]

theorem generator_estimate (H : Hypothesis K) (hc : NormAlternative K)
    {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ A U : ℝ, 0 ≤ A ∧ 0 ≤ U ∧
    ∀ χ : I → HeckeCharacter K, ∃ D : ∀ (i : I) (ψ : ClassChar K),
      Regularized ((idealClassMap K).twist (χ i) ψ),
    ∀ {b : ℕ}, ∀ P : ∀ i, PrincipalData (χ i) b,
    ∀ {B T C M : I → ℝ} {X r R : ℝ}, (∀ i, 1 ≤ B i) → (∀ i, 1 ≤ T i) →
    (∀ i, 0 ≤ C i) → 1 ≤ X → (∀ i, 0 ≤ M i) → 0 < r → 0 < R →
    (∀ i ψ, DiskGrowth (D i ψ) (B i) (T i) (C i)) →
    ∀ f : I → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (f i)) →
    (∀ i x, f i x ≠ 0 → x ∈ Icc r R) → (∀ i x, 0 < x → ‖f i x‖ ≤ M i) →
    ∀ g : PrimeElement K → ℂ, Summable g →
    (∀ p, HasSum (fun i => classTest (χ i) 1 (f i) X p) (generatorSum g p)) →
    ∀ E : ℝ, HasSum (fun i => classError A U θ (B i) (T i) (C i) X (M i) R (f i)) E →
    (∀ i, ¬ ((P i).residue = 1 ∧ ∀ x, mixedEmbedding.norm x ≠ 0 → (P i).angular x = 1)) →
    ‖∑' x, g x‖ ≤ E := by
  obtain ⟨A,U,hA,hU,h⟩ := smooth_prime_class H hc hθ
  refine ⟨A,U,hA,hU,?_⟩
  intro χ
  choose D hd using fun i => h (χ i)
  refine ⟨D,?_⟩
  intro b P B T C M X r R hB hT hC hX hM hr hR hg f hf hs hm g hi ht E hE hne
  have hsum := generator_modes χ f (X := X) (R := R) (by linarith)
    (fun i x hx => (hs i x hx).2) g hi ht
  apply hsum.norm_le_of_bounded hE
  intro i
  have he := (hd i (P i) (hB i) (hT i) (hC i) hX (hM i) hr hR (hg i)
    (f i) (hf i) (hs i) (hm i) 1).2
  rw [(P i).no_class_pole (idealClassMap K) (hne i), sub_zero] at he
  exact he

end SarnakK.Hecke
