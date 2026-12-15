module

public import SarnakK.ClassAverage
public import SarnakK.UnramifiedTwist
public import SarnakK.SmoothedPrimeIdeals
public import SarnakK.HeckeCenter

/-!
# Smooth prime sums in one ideal class

The pole and the disk bound refer to the same chosen regularization for
each twist. All constants preceding the choice of character are uniform.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain Set
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]

abbrev ClassChar (K : Type) [Field K] [NumberField K] := ClassDual (ClassGroup (𝓞 K))

def classTest (χ : HeckeCharacter K) (c : ClassGroup (𝓞 K)) (f : ℝ → ℂ)
    (X : ℝ) (p : HeightOneSpectrum (𝓞 K)) : ℂ :=
  if primeClass K p = c then primeTest χ f X p else 0

theorem classTest_principal (χ : HeckeCharacter K) (f : ℝ → ℂ)
    (X : ℝ) (p : HeightOneSpectrum (𝓞 K)) :
    classTest χ 1 f X p = if p.asIdeal.IsPrincipal then primeTest χ f X p else 0 := by
  simp only [classTest, primeClass_eq_one_iff]

theorem ClassMap.test_sum (C : ClassMap K) (χ : HeckeCharacter K)
    (c : ClassGroup (𝓞 K)) (f : ℝ → ℂ) (X : ℝ)
    (hs : ∀ ψ : ClassChar K, Summable (primeTest (C.twist χ ψ) f X)) :
    HasSum (classTest χ c f X)
      (classMean c (fun ψ => ∑' p, primeTest (C.twist χ ψ) f X p)) := by
  refine classMean_hasSum c (primeClass K) (primeTest χ f X)
    (fun ψ => primeTest (C.twist χ ψ) f X) _ ?_ (fun ψ => (hs ψ).hasSum)
  intro ψ p
  simp only [primeTest, C.twist_value]
  ring

def classError (A U θ B T C X M R : ℝ) (f : ℝ → ℂ) : ℝ :=
  mellinCost f * (shiftCost B T (180000 * (C + U + 1)) + 10) * X ^ sigma₀ / 2 +
    A * (M * (R * X) ^ θ)

theorem ClassMap.smooth_class (L : ClassMap K) (H : Hypothesis K) {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ A U : ℝ, 0 ≤ A ∧ 0 ≤ U ∧ ∀ χ : HeckeCharacter K,
      ∃ D : ∀ ψ : ClassChar K, Regularized (L.twist χ ψ),
      ∀ {B T C X M r R : ℝ}, 1 ≤ B → 1 ≤ T → 0 ≤ C → 1 ≤ X → 0 ≤ M → 0 < r → 0 < R →
      (∀ ψ, DiskGrowth (D ψ) B T C) → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
      (∀ x, f x ≠ 0 → x ∈ Icc r R) → (∀ x, 0 < x → ‖f x‖ ≤ M) →
      ∀ c : ClassGroup (𝓞 K), Summable (classTest χ c f X) ∧
      ‖(∑' p, classTest χ c f X p) -
        classMean c (fun ψ => poleMain (D ψ).pole (scaleWeight X (mellin f)))‖ ≤
          classError A U θ B T C X M R f := by
  obtain ⟨A,hA,ha⟩ := smooth_prime_ideals H hθ
  obtain ⟨U,hU,hu⟩ := strip_of_disk_growth H
  refine ⟨A,U,hA,hU,?_⟩
  intro χ
  choose D hd using fun ψ : ClassChar K => ha (L.twist χ ψ)
  refine ⟨D,?_⟩
  intro B T C X M r R hB hT hC hX hM hr hR hg f hf hs hm c
  have hc : 0 ≤ 180000 * (C + U + 1) := by positivity
  have h (ψ : ClassChar K) := hd ψ hB hT hc hX hM hr hR
    (hu _ (D ψ) B T C hB hT hC (hg ψ)) f hf hs hm
  have ht := L.test_sum χ c f X (fun ψ => (h ψ).1)
  refine ⟨ht.summable,?_⟩
  rw [ht.tsum_eq]
  exact classMean_error c _ _ (fun ψ => (h ψ).2)

end SarnakK.Hecke
