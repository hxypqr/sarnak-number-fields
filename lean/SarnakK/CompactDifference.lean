module

public import SarnakK.CompactFourier

/-!
# Finite differences on a compact abelian group

The forward translation evaluates the function at h * x. With the
conjugate character in the Fourier integral this gives the multiplier
χ(h) - 1. The final bound uses the uniform norm of the actual iterated
difference, so the step h may be chosen separately for each frequency.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory
open scoped ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G]

section Difference
variable [IsTopologicalGroup G]

def difference (h : G) (F : C(G, ℂ)) : C(G, ℂ) :=
  ⟨fun x => F (h * x) - F x,
    (F.continuous.comp ((continuous_const (y := h)).mul continuous_id)).sub F.continuous⟩

theorem difference_apply (h : G) (F : C(G, ℂ)) (x : G) :
    difference h F x = F (h * x) - F x := rfl

theorem difference_succ_apply (h : G) (F : C(G, ℂ)) (k : ℕ) (x : G) :
    (difference h)^[k+1] F x =
      (difference h)^[k] F (h * x) - (difference h)^[k] F x := by
  rw [Function.iterate_succ_apply', difference_apply]

end Difference

variable [CompactSpace G] [MeasurableSpace G] (μ : Measure G) [IsProbabilityMeasure μ]

theorem coeff_norm_le (F : C(G, ℂ)) (χ : G →ₜ* Circle) :
    ‖coeff μ F χ‖ ≤ ‖F‖ := by
  have hb : ∀ᵐ x ∂μ, ‖conj (χ x : ℂ) * F x‖ ≤ ‖F‖ :=
    Filter.Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]
      exact F.norm_coe_le_norm x
  have ht := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun x => conj (χ x : ℂ) * F x) hb
  simpa only [coeff, probReal_univ, mul_one] using ht

variable [BorelSpace G] [μ.IsHaarMeasure] [IsTopologicalGroup G]

omit [IsProbabilityMeasure μ] in
theorem coeff_difference (h : G) (F : C(G, ℂ)) (χ : G →ₜ* Circle) :
    coeff μ (difference h F) χ = ((χ h : ℂ) - 1) * coeff μ F χ := by
  have hχ : Continuous (fun x => conj (χ x : ℂ)) := by
    simp_rw [← Circle.coe_inv_eq_conj]
    exact (wave χ⁻¹).continuous
  have hg : Integrable (fun x => conj (χ x : ℂ) * F x) μ :=
    (hχ.mul F.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hshift : Continuous (fun x => F (h * x)) :=
    F.continuous.comp ((continuous_const (y := h)).mul continuous_id)
  have hg' : Integrable (fun x => conj (χ x : ℂ) * F (h * x)) μ :=
    (hχ.mul hshift).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hu : (χ h : ℂ) * conj (χ h : ℂ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  have he (x : G) : conj (χ x : ℂ) * F (h * x) =
      (χ h : ℂ) * (conj (χ (h * x) : ℂ) * F (h * x)) := by
    rw [map_mul χ, Circle.coe_mul, map_mul (starRingEnd ℂ), ← mul_assoc, ← mul_assoc, hu, one_mul]
  have ht := integral_mul_left_eq_self (μ := μ) (fun x => conj (χ x : ℂ) * F x) h
  unfold coeff
  simp_rw [difference_apply, mul_sub]
  rw [integral_sub hg' hg, sub_mul, one_mul]
  simp_rw [he]
  rw [integral_const_mul, ht]

omit [IsProbabilityMeasure μ] in
theorem coeff_difference_iterate (h : G) (F : C(G, ℂ)) (χ : G →ₜ* Circle) (k : ℕ) :
    coeff μ ((difference h)^[k] F) χ = ((χ h : ℂ) - 1) ^ k * coeff μ F χ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_difference, ih, pow_succ', mul_assoc]

theorem coeff_le_difference (h : G) (F : C(G, ℂ)) (χ : G →ₜ* Circle) (k : ℕ)
    (hh : 1 / 2 < ‖(χ h : ℂ) - 1‖) :
    ‖coeff μ F χ‖ ≤ 2 ^ k * ‖(difference h)^[k] F‖ := by
  have hb := coeff_norm_le μ ((difference h)^[k] F) χ
  rw [coeff_difference_iterate, norm_mul, norm_pow] at hb
  have hp : 1 ≤ (2 * ‖(χ h : ℂ) - 1‖) ^ k := one_le_pow₀ (by linarith)
  rw [mul_pow] at hp
  calc
    _ ≤ 2 ^ k * ‖(χ h : ℂ) - 1‖ ^ k * ‖coeff μ F χ‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hp
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hb (by positivity)

end SarnakK.CompactFourier
