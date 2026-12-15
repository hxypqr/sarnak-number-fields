module

public import SarnakK.HeckeRemovePowers
public import SarnakK.MellinDecay
public import SarnakK.HeckeSmoothed

/-!
# Smooth Hecke sums over prime ideals

This is an estimate on prime ideals. The application to elements still
needs the extension of the prescribed character, the principal-class
filter, and the expansion along the unit lattice.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Set
open scoped ContDiff

variable {K : Type} [Field K] [NumberField K]

def primeTest (χ : HeckeCharacter K) (f : ℝ → ℂ) (X : ℝ)
    (p : HeightOneSpectrum (𝓞 K)) : ℂ :=
  (Real.log (Ideal.absNorm p.asIdeal : ℝ) : ℂ) * primeValue χ p *
    f ((Ideal.absNorm p.asIdeal : ℝ) / X)

theorem primeTest_eq (χ : HeckeCharacter K) (f : ℝ → ℂ) (X : ℝ)
    (p : HeightOneSpectrum (𝓞 K)) :
    primeTest χ f X p = smoothTerm χ f X (p,0) := by
  simp only [primeTest, smoothTerm, powerLog, powerIdeal, zero_add, pow_one, coeff_prime]

theorem smooth_prime_ideals (H : Hypothesis K) {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ χ : HeckeCharacter K, ∃ D : Regularized χ,
      ∀ {B T C X M r R : ℝ}, 1 ≤ B → 1 ≤ T → 0 ≤ C → 1 ≤ X → 0 ≤ M → 0 < r → 0 < R →
      StripControl D B T C → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
      (∀ x, f x ≠ 0 → x ∈ Icc r R) → (∀ x, 0 < x → ‖f x‖ ≤ M) →
      Summable (primeTest χ f X) ∧
      ‖(∑' p, primeTest χ f X p) - poleMain D.pole (scaleWeight X (mellin f))‖ ≤
        mellinCost f * (shiftCost B T C + 10) * X ^ sigma₀ / 2 + A * (M * (R * X) ^ θ) := by
  obtain ⟨A,hA,hd⟩ := drop_higher H hθ
  refine ⟨A,hA,?_⟩
  intro χ
  obtain ⟨D⟩ := regularize H χ
  refine ⟨D,?_⟩
  intro B T C X M r R hB hT hC hX hM hr hR hl f hf hs hm
  obtain ⟨hi,h⟩ := D.smoothed hB hT hC (mellinCost_nonneg f) hX hl hr hf.continuous hs
    (mellin_fourth hr hf hs)
  have he := hd χ f X R M (by linarith) hR hM hm
    (fun x hx => Classical.byContradiction fun hne => hx.not_ge (hs x hne).2)
    _ hi.hasSum
  simp_rw [show primeTest χ f X = fun p => smoothTerm χ f X (p,0) from
    funext (primeTest_eq χ f X)]
  refine ⟨hi.comp_injective (i := fun p => (p,0)) (fun _ _ e => congrArg Prod.fst e),?_⟩
  rw [norm_sub_rev] at he
  let S := ∑' q, smoothTerm χ f X q
  let P := ∑' p : HeightOneSpectrum (𝓞 K), smoothTerm χ f X (p,0)
  let m := poleMain D.pole (scaleWeight X (mellin f))
  have ht := norm_add_le (P - S) (S - m)
  rw [sub_add_sub_cancel] at ht
  exact ht.trans ((add_le_add he h).trans_eq (add_comm _ _))

end SarnakK.Hecke
