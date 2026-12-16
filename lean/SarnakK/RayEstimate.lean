module

public import SarnakK.RayCharacter
public import SarnakK.UnitExpansion
public import SarnakK.GeneratorEstimate

/-!
# Cancellation for a nontrivial residue twist

Start with an angular family compatible with a fixed residue character
on global units. The Hecke extensions and all class twists are chosen
inside the proof. The hypotheses about the unit expansion involve
only the original data. They make no reference to the extensions.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K I : Type} [Field K] [NumberField K] {b : ℕ}

theorem MatchesRay.twist {φ : mixedEmbedding.mixedSpace K → ℂ} {χ : HeckeCharacter K}
    (h : MatchesRay b φ χ) (ψ : ClassChar K) :
    MatchesRay b φ ((idealClassMap K).twist χ ψ) := by
  intro u hu
  let q := QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)
  have he : (idealClassMap K).toClass (q u) = 1 := by
    change ideleClassProd K u.val = 1
    rw [ideleClassProd_apply]
    apply finprod_eq_one_of_forall_eq_one
    intro v
    rw [u.property v,WithZero.log_one,neg_zero,zpow_zero]
  change ((idealClassMap K).twist χ ψ (q u) : ℂ) = _
  rw [ClassMap.twist_apply, he, show Additive.ofMul (1 : ClassGroup (𝓞 K)) = 0 from rfl,
    ψ.map_zero_eq_one,mul_one]
  exact h u hu

def rayMode (η : MulChar (labelRing K b) ℂ) (φ : mixedEmbedding.mixedSpace K → ℂ)
    (f : ℝ → ℂ) (X : ℝ) (x : PrimeElement K) : ℂ :=
  (Real.log (Ideal.absNorm (primePlace x).asIdeal : ℝ) : ℂ) *
    (η (reduceLabel K b x.val) * φ (arch K x.val)) *
    f ((Ideal.absNorm (primePlace x).asIdeal : ℝ) / X)

theorem ray_estimate (H : Hypothesis K) (hc : NormAlternative K)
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
    ∀ {B T C M : I → ℝ} {X r R : ℝ}, (∀ i, 1 ≤ B i) → (∀ i, 1 ≤ T i) →
    (∀ i, 0 ≤ C i) → 1 ≤ X → (∀ i, 0 ≤ M i) → 0 < r → 0 < R →
    (b : ℝ) ^ Module.finrank ℚ K < r * X →
    (∀ i ψ, DiskGrowth (D i ψ) (B i) (T i) (C i)) →
    ∀ f : I → ℝ → ℂ, (∀ i, ContDiff ℝ ∞ (f i)) →
    (∀ i x, f i x ≠ 0 → x ∈ Icc r R) → (∀ i x, 0 < x → ‖f i x‖ ≤ M i) →
    ∀ g : PrimeElement K → ℂ, Summable g →
    (∀ x : PrimeElement K, ¬ IsUnit (reduceLabel K b x.val) → g x = 0) →
    (∀ x : PrimeElement K, IsUnit (reduceLabel K b x.val) →
      HasSum (fun i => rayMode η (φ i) (f i) X x) (∑' u : (𝓞 K)ˣ, g (unitTranslate x u))) →
    ∀ E : ℝ, HasSum (fun i => classError A U θ (B i) (T i) (C i) X (M i) R (f i)) E →
    ‖∑' x, g x‖ ≤ E := by
  obtain ⟨A,U,hA,hU,h⟩ := generator_estimate (I := I) H hc hθ
  refine ⟨A,U,hA,hU,?_⟩
  intro b hb η hη φ ha hhom hcompat
  choose χ P hp using fun i => realize_principal_data hb η (φ i) (ha i) (hhom i) (hcompat i)
  obtain ⟨D,hd⟩ := h χ
  refine ⟨χ,D,?_,fun i ψ => (hp i).2.2.1.twist ψ,fun i => (hp i).2.2.2,?_⟩
  · intro i x hx hu
    rw [(P i).value x hx hu,(hp i).1,(hp i).2.1]
  intro B T C M X r R hB hT hC hX hM hr hR hcut hg f hf hs hm g hi hz hu E hE
  have ht := unit_expansion χ P f g hb (by linarith : 0 < X) hcut
    (fun i x hx => (hs i x hx).1) hz (fun x hx => (hu x hx).congr_fun fun i => by
      unfold unitMode rayMode
      rw [(hp i).1,(hp i).2.1])
  exact hd P hB hT hC hX hM hr hR hg f hf hs hm g hi ht E hE
    (fun i he => hη ((hp i).1.symm.trans he.1))

end SarnakK.Hecke
