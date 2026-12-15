module

public import SarnakK.UnitExpansion
public import SarnakK.ClassPrimeEstimate

/-!
# Prime-element estimate with a distinguished constant mode

When the constant mode has the trivial Hecke extension, its contribution
is the Mellin mass divided by the class number. Only the expansion over
the units of a coprime generator is required.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.ColourMatrix
open scoped Classical ContDiff

variable {K I : Type} [Field K] [NumberField K]

theorem generator_estimate_main (H : Hypothesis K) (hc : NormAlternative K)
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
    0 < b → (b : ℝ) ^ Module.finrank ℚ K < r * X →
    (∀ x : PrimeElement K, ¬ IsUnit (reduceLabel K b x.val) → g x = 0) →
    (∀ x : PrimeElement K, IsUnit (reduceLabel K b x.val) →
      HasSum (fun i => unitMode (P i) (f i) X x) (∑' u : (𝓞 K)ˣ, g (unitTranslate x u))) →
    ∀ E : ℝ, HasSum (fun i => classError A U θ (B i) (T i) (C i) X (M i) R (f i)) E →
    ∀ i₀ : I, χ i₀ = 1 →
    (∀ i, i ≠ i₀ → ¬ ((P i).residue = 1 ∧ ∀ x, mixedEmbedding.norm x ≠ 0 → (P i).angular x = 1)) →
    ‖(∑' x, g x) - (X : ℂ) * mellin (f i₀) 1 /
      (Fintype.card (ClassGroup (𝓞 K)) : ℂ)‖ ≤ E := by
  obtain ⟨A,U,hA,hU,h⟩ := smooth_prime_class H hc hθ
  refine ⟨A,U,hA,hU,?_⟩
  intro χ
  choose D hd using fun i => h (χ i)
  refine ⟨D,?_⟩
  intro b P B T C M X r R hB hT hC hX hM hr hR hg f hf hs hm g hi hb hcut hv hu E hE i₀ h₀ hne
  have ht := unit_expansion χ P f g hb (by linarith : 0 < X) hcut
    (fun i x hx => (hs i x hx).1) hv hu
  have hsum := generator_modes χ f (X := X) (R := R) (by linarith)
    (fun i x hx => (hs i x hx).2) g hi ht
  let m := (X : ℂ) * mellin (f i₀) 1 / (Fintype.card (ClassGroup (𝓞 K)) : ℂ)
  refine (hsum.sub (hasSum_ite_eq i₀ m)).norm_le_of_bounded hE ?_
  intro i
  have he := (hd i (P i) (hB i) (hT i) (hC i) hX (hM i) hr hR (hg i)
    (f i) (hf i) (hs i) (hm i) 1).2
  by_cases hix : i = i₀
  · subst i
    have heq : classMain (idealClassMap K) (χ i₀) 1 (scaleWeight X (mellin (f i₀))) = m := by
      unfold m
      rw [h₀, classMain_one, scaleWeight, Complex.cpow_one]
    rw [heq] at he
    rw [ite_eq_left (rfl : i₀ = i₀)]
    exact he
  · rw [(P i).no_class_pole (idealClassMap K) (hne i hix)] at he
    rw [ite_eq_right hix]
    exact he

end SarnakK.Hecke
