module

public import SarnakK.ClassPole
public import SarnakK.IdeleClassMap
public import SarnakK.LocalExtension

/-!
# The class-filtered prime estimate with an explicit main term

The assumptions beyond the zero-free hypothesis are the norm-character
alternative and growth on the disks for the chosen continuations.
The finite class map is constructed in IdeleClassMap.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set
open scoped ContDiff Classical nonZeroDivisors

variable {K : Type} [Field K] [NumberField K]

def oneData (K : Type) [Field K] [NumberField K] :
    PrincipalData (1 : HeckeCharacter K) 1 where
  pos := Nat.zero_lt_one
  residue := 1
  angular := fun _ => 1
  one := rfl
  hom := fun _ _ _ _ => rfl
  cont := fun _ _ => continuousAt_const
  value := by
    intro x hx hu
    have hJ : Ideal.span ({x} : Set (𝓞 K)) ≠ ⊥ := by
      rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [coeff_one _ hJ, MulChar.one_apply hu, one_mul]

theorem classMain_one (L : ClassMap K) (c : ClassGroup (𝓞 K)) (w : ℂ → ℂ) :
    classMain L 1 c w = w 1 / (Fintype.card (ClassGroup (𝓞 K)) : ℂ) := by
  have hz : TrivialCoeffs (L.twist 1 0) := by
    intro J hJ
    let A : (Ideal (𝓞 K))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero hJ⟩
    have he := L.twist_coeff 1 0 A
    rw [coeff_one A.val hJ, one_mul] at he
    exact he
  unfold classMain
  split
  next h =>
    have he := L.unique_trivial (Classical.choose_spec h) hz
    rw [he]
    change w 1 * 1 / _ = _
    rw [mul_one]
  next hn => exact (hn ⟨0,hz⟩).elim

/-- Each twist has the same error budget. The sole possible pole is
detected by its coefficients, independently of the choice of continuation. -/
theorem smooth_prime_class (H : Hypothesis K) (hc : NormAlternative K)
    {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ A U : ℝ, 0 ≤ A ∧ 0 ≤ U ∧ ∀ χ : HeckeCharacter K,
      ∃ D : ∀ ψ : ClassChar K, Regularized ((idealClassMap K).twist χ ψ),
      ∀ {b : ℕ}, PrincipalData χ b →
      ∀ {B T C X M r R : ℝ}, 1 ≤ B → 1 ≤ T → 0 ≤ C → 1 ≤ X → 0 ≤ M → 0 < r → 0 < R →
      (∀ ψ, DiskGrowth (D ψ) B T C) → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
      (∀ x, f x ≠ 0 → x ∈ Icc r R) → (∀ x, 0 < x → ‖f x‖ ≤ M) →
      ∀ c : ClassGroup (𝓞 K), Summable (classTest χ c f X) ∧
      ‖(∑' p, classTest χ c f X p) - classMain (idealClassMap K) χ c
          (scaleWeight X (mellin f))‖ ≤ classError A U θ B T C X M R f := by
  obtain ⟨A,U,hA,hU,h⟩ := (idealClassMap K).smooth_class H hθ
  refine ⟨A,U,hA,hU,?_⟩
  intro χ
  obtain ⟨D,hd⟩ := h χ
  refine ⟨D,?_⟩
  intro b P B T C X M r R hB hT hC hX hM hr hR hg f hf hs hm c
  rw [← P.class_poles (idealClassMap K) hc D c]
  exact hd hB hT hC hX hM hr hR hg f hf hs hm c

theorem smooth_count_class (H : Hypothesis K) (hc : NormAlternative K)
    {θ : ℝ} (hθ : 1 / 2 < θ) :
    ∃ A U : ℝ, 0 ≤ A ∧ 0 ≤ U ∧
      ∃ D : ∀ ψ : ClassChar K, Regularized ((idealClassMap K).twist 1 ψ),
      ∀ {B T C X M r R : ℝ}, 1 ≤ B → 1 ≤ T → 0 ≤ C → 1 ≤ X → 0 ≤ M → 0 < r → 0 < R →
      (∀ ψ, DiskGrowth (D ψ) B T C) → ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f →
      (∀ x, f x ≠ 0 → x ∈ Icc r R) → (∀ x, 0 < x → ‖f x‖ ≤ M) →
      ∀ c : ClassGroup (𝓞 K),
      ‖(∑' p, classTest 1 c f X p) -
          (X : ℂ) * mellin f 1 / (Fintype.card (ClassGroup (𝓞 K)) : ℂ)‖ ≤
        classError A U θ B T C X M R f := by
  obtain ⟨A,U,hA,hU,h⟩ := smooth_prime_class H hc hθ
  obtain ⟨D,hd⟩ := h 1
  refine ⟨A,U,hA,hU,D,?_⟩
  intro B T C X M r R hB hT hC hX hM hr hR hg f hf hs hm c
  have he := (hd (oneData K) hB hT hC hX hM hr hR hg f hf hs hm c).2
  rw [classMain_one, scaleWeight, Complex.cpow_one] at he
  exact he

end SarnakK.Hecke
