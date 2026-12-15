module

public import SarnakK.TwistComparison

/-!
# Uniform analytic conditions for finite character twists

Multiplication by a finite character preserves all magnitude bounds.
A vanishing complex off-diagonal integral yields zero for the real
part after every rotation by a character.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory
open scoped Classical BigOperators ComplexConjugate

variable {Ω V I J G : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [CommGroup G] [Fintype G]

private theorem weighted_abs_integrable {w : Ω → ℝ} (hw : Integrable w μ)
    (f : Ω → ℝ) (hf : Measurable f) {B : ℝ} (hB : ∀ ξ, |f ξ| ≤ B) :
    Integrable (fun ξ => w ξ * f ξ) μ := by
  refine (hw.norm.mul_const B).mono' (hw.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun ξ => by
    change ‖w ξ * f ξ‖ ≤ ‖w ξ‖ * B
    rw [norm_mul, Real.norm_eq_abs (f ξ)]
    exact mul_le_mul_of_nonneg_left (hB ξ) (norm_nonneg _)

omit [MeasurableSpace Ω] in
private theorem norm_twist (z : Ω → V → ℂ) (a : V → G) (ψ : DualLabels G) (ξ : Ω) (x : V) :
    ‖twist z a ψ ξ x‖ = ‖z ξ x‖ := by
  rw [twist, norm_mul, ψ.norm_apply, mul_one]

omit [Fintype G] in
theorem twist_separated (z : Ω → V → ℂ) (a : V → G) (w : Ω → ℝ)
    (hw : Integrable w μ) (hz : ∀ x, Measurable (fun ξ => z ξ x))
    (hu : ∀ ξ x, ‖z ξ x‖ = 1)
    (ho : ∀ x y, x ≠ y → (∫ ξ, (w ξ : ℂ) * (z ξ x * conj (z ξ y)) ∂μ) = 0)
    (ψ : DualLabels G) (x y : V) (hxy : x ≠ y) :
    kernel μ (phase (twist z a ψ)) w x y = 0 := by
  let f := fun ξ => (w ξ : ℂ) * (z ξ x * conj (z ξ y))
  let c := ψ (Additive.ofMul (a x)) * conj (ψ (Additive.ofMul (a y)))
  have hw' : Integrable (fun ξ => (w ξ : ℂ)) μ := hw.ofReal
  have hm : Measurable (fun ξ => z ξ x * conj (z ξ y)) := by
    have hx := hz x
    have hy := hz y
    fun_prop
  have hi : Integrable f μ := by
    refine hw'.norm.mono' (hw'.aestronglyMeasurable.mul hm.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun ξ => by
      change ‖f ξ‖ ≤ ‖(w ξ : ℂ)‖
      simp only [f, norm_mul, Complex.norm_conj, hu, mul_one, le_refl]
  have he (ξ : Ω) : w ξ * phase (twist z a ψ) ξ x y = Complex.reCLM (f ξ * c) := by
    have hre (s : ℝ) (v : ℂ) : s * v.re = ((s : ℂ) * v).re := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change w ξ * phase (twist z a ψ) ξ x y = (f ξ * c).re
    rw [phase, hre]
    apply congrArg Complex.re
    simp only [twist, f, c, map_mul]
    ring
  have h0 : (∫ ξ, f ξ ∂μ) = 0 := ho x y hxy
  unfold kernel
  simp_rw [he]
  rw [Complex.reCLM.integral_comp_comm (hi.mul_const c), integral_mul_const, h0,
    zero_mul, map_zero]

theorem twist_pairInt (z : Ω → V → ℂ) (χ : Ω → I → ℂ) (a : V → G) (g : I → G)
    (w : Ω → ℝ) {L : ℝ} (hw : Integrable w μ) (hz : ∀ x, Measurable (fun ξ => z ξ x))
    (hu : ∀ ξ x, ‖z ξ x‖ = 1) (hχ : ∀ p, Measurable (fun ξ => χ ξ p))
    (hL : ∀ ξ p, ‖χ ξ p‖ ≤ L) (x y : V) (p q : I) (ψ : DualLabels G) :
    Integrable (fun ξ => w ξ * pairPhase (twist z a ψ) (twist χ (fun i => (g i)⁻¹) ψ)
      x y p q ξ) μ := by
  refine weighted_abs_integrable hw _ ?_ (B := L * L) ?_
  · have hx := twist_meas z a ψ hz x
    have hy := twist_meas z a ψ hz y
    have hp := twist_meas χ (fun i => (g i)⁻¹) ψ hχ p
    have hq := twist_meas χ (fun i => (g i)⁻¹) ψ hχ q
    unfold pairPhase
    fun_prop
  · intro ξ
    unfold pairPhase
    refine (Complex.abs_re_le_norm _).trans ?_
    simp only [norm_mul, Complex.norm_conj, norm_twist, hu, one_mul]
    exact mul_le_mul (hL ξ p) (hL ξ q) (norm_nonneg _) ((norm_nonneg _).trans (hL ξ p))

variable [Fintype I]

theorem twist_densityInt (χ : Ω → I → ℂ) (g : I → G) (w : Ω → ℝ) {L : ℝ}
    (hw : Integrable w μ) (hχ : ∀ p, Measurable (fun ξ => χ ξ p))
    (hL : ∀ ξ p, ‖χ ξ p‖ ≤ L) (ψ : DualLabels G) :
    Integrable (primeDensity w (twist χ (fun i => (g i)⁻¹) ψ)) μ := by
  let T := twist χ (fun i => (g i)⁻¹) ψ
  have hs (S : Finset I) : Measurable (fun ξ => ∑ p ∈ S, T ξ p) := by
    induction S using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact measurable_const
    | @insert p S hp ih =>
      simp only [Finset.sum_insert hp]
      exact (twist_meas χ (fun i => (g i)⁻¹) ψ hχ p).add ih
  refine weighted_abs_integrable hw (fun ξ => ‖∑ p, T ξ p‖ ^ 2) ?_
    (B := ((Fintype.card I : ℝ) * L) ^ 2) ?_
  · simp only [sq]
    exact (hs Finset.univ).norm.mul (hs Finset.univ).norm
  · intro ξ
    rw [abs_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc
      _ ≤ ∑ p, ‖T ξ p‖ := norm_sum_le _ _
      _ ≤ ∑ _p : I, L := Finset.sum_le_sum fun p _ => by
        unfold T
        rw [norm_twist]
        exact hL ξ p
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {A : Finset V} {E : Finset ((↥A × J) × (↥A × J))} {Y N C W e : ℝ}

theorem twistInput_of_bounds (D : EdgeData μ I E Y N C W e) (a : ↥A → G) (g : I → G)
    {L : ℝ} (hw : Integrable D.w μ) (hχ : ∀ p, Measurable (fun ξ => D.χ ξ p))
    (hL : ∀ ξ p, ‖D.χ ξ p‖ ≤ L)
    (ho : ∀ x y, x ≠ y →
      (∫ ξ, (D.b ξ : ℂ) * (D.z ξ x * conj (D.z ξ y)) ∂μ) = 0)
    (hp : ∀ (ψ : DualLabels G) ξ,
      ‖∑ p, twist D.χ (fun i => (g i)⁻¹) ψ ξ p‖ ≤ principalPart D.main ψ ξ + e) :
    TwistInput D a g :=
  ⟨hp, twist_pairInt D.z D.χ a g D.w hw D.meas D.unit hχ hL,
    twist_densityInt D.χ g D.w hw hχ hL,
    twist_separated D.z a D.b D.smoothInt D.meas D.unit ho⟩

end SarnakK.Frequency
