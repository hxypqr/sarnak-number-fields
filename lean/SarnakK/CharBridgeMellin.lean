module

public import SarnakK.CharBridgeSeries
public import SarnakK.HeckeMellin

/-! # Mellin inversion of a Liouville-weighted ideal sum -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open MeasureTheory Complex NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

private theorem ideal_countable (K : Type) [Field K] [NumberField K] :
    Countable (Ideal (𝓞 K)) := by
  let : Ring.HasFiniteQuotients (𝓞 K) := .of_module_finite ℤ _
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n : ℕ =>
    (Ring.HasFiniteQuotients.finite_absNorm_le (S := 𝓞 K) n).countable)).mono ?_
  intro J _
  exact Set.mem_iUnion.mpr ⟨Ideal.absNorm J,le_refl (Ideal.absNorm J)⟩

theorem Regularized.integral_signed_series (D : Regularized χ)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ → ℂ)
    (hs : Continuous s) (h0 : 1 < (s 0).re) (hline : ∀ y, (s y).re = (s 0).re)
    (w : ℝ → ℂ) (hw : Integrable w) :
    HasSum (fun J => ∫ y, w y * sift S (signedTerm χ (s y)) J)
      (∫ y, w y * D.signedSeries S (s y)) := by
  let : Countable (Ideal (𝓞 K)) := ideal_countable K
  have hsum := (D.signedSeries_hasSum S h0).summable.norm
  refine hasSum_integral_of_dominated_convergence
    (F := fun J y => w y * sift S (signedTerm χ (s y)) J)
    (fun J y => ‖w y‖ * ‖sift S (signedTerm χ (s 0)) J‖) ?_ ?_ ?_ ?_ ?_
  · intro J
    have hc : Continuous (fun y => sift S (signedTerm χ (s y)) J) := by
      by_cases h : ∀ p ∈ S, ¬ p.asIdeal ∣ J
      · simp only [sift,ite_eq_left h,signedTerm]
        exact continuous_const.mul ((idealTerm_diff χ J).continuous.comp hs)
      · simp only [sift,ite_eq_right h]
        exact continuous_const
    exact hw.aestronglyMeasurable.mul hc.aestronglyMeasurable
  · intro J
    refine ae_of_all _ fun y => ?_
    rw [norm_mul]
    by_cases h : J = ⊥
    · simp [sift,signedTerm,h,idealTerm_bot]
    have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h)
    by_cases h' : ∀ p ∈ S, ¬ p.asIdeal ∣ J
    · simp only [sift,ite_eq_left h']
      simp [signedTerm,idealTerm,Complex.norm_natCast_cpow_of_pos hn,hline y]
    · simp [sift,h']
  · exact ae_of_all _ fun y => hsum.mul_left ‖w y‖
  · simp_rw [tsum_mul_left]
    exact hw.norm.mul_const _
  · exact ae_of_all _ fun y => (D.signedSeries_hasSum S (by rw [hline y]; exact h0)).mul_left _

def smoothSigned (χ : HeckeCharacter K) (f : ℝ → ℂ) (X : ℝ) (J : Ideal (𝓞 K)) :=
  idealSign J * coeff χ J * f ((Ideal.absNorm J : ℝ) / X)

private theorem signed_kernel {X : ℝ} (hX : 0 < X) (w : ℂ → ℂ) (z : ℂ)
    (χ : HeckeCharacter K) (J : Ideal (𝓞 K)) :
    scaleWeight X w z * signedTerm χ z J = (idealSign J * coeff χ J) *
      (((((Ideal.absNorm J : ℝ) / X : ℝ) : ℂ) ^ (-z)) • w z) := by
  rw [signedTerm,idealTerm,scaleWeight,smul_eq_mul,Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg _) hX.le,Complex.ofReal_natCast,
    Complex.cpow_neg (X : ℂ),div_inv_eq_mul]
  ring

theorem Regularized.mellin_signed (D : Regularized χ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    {a X : ℝ} (ha : 1 < a) (hX : 0 < X)
    (f : ℝ → ℂ) (hf : MellinConvergent f (a : ℂ))
    (hm : Complex.VerticalIntegrable (mellin f) a) (hc : ∀ x : ℝ, 0 < x → ContinuousAt f x) :
    HasSum (sift S (smoothSigned χ f X))
      ((1 / (2 * Real.pi) : ℝ) • ∫ y, vertical
        (fun z => scaleWeight X (mellin f) z * D.signedSeries S z) a y) := by
  let s := fun y : ℝ => (a : ℂ) + y * I
  have hs : Continuous s := by unfold s; fun_prop
  have hre (y : ℝ) : (s y).re = a := by simp [s]
  have hi : Integrable (fun y => mellin f (s y)) := hm
  have hw : Integrable (fun y => scaleWeight X (mellin f) (s y)) := by
    refine hi.bdd_mul (f := fun y => (X : ℂ) ^ (s y)) (c := X ^ a)
      (hs.const_cpow (.inl (Complex.ofReal_ne_zero.mpr hX.ne'))).aestronglyMeasurable ?_
    exact ae_of_all _ fun y => by rw [Complex.norm_cpow_eq_rpow_re_of_pos hX,hre y]
  have h := D.integral_signed_series S s hs (by rw [hre]; exact ha)
    (fun y => (hre y).trans (hre 0).symm) (fun y => scaleWeight X (mellin f) (s y)) hw
  refine (h.const_smul (1 / (2 * Real.pi) : ℝ)).congr_fun ?_
  intro J
  by_cases hp : ∀ p ∈ S, ¬ p.asIdeal ∣ J
  · simp only [sift,ite_eq_left hp,smoothSigned]
    by_cases hj : J = ⊥
    · simp [hj,signedTerm,idealTerm_bot,coeff]
    have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hj)
    have hx := div_pos (Nat.cast_pos.mpr hn : (0 : ℝ) < _) hX
    rw [← mellinInv_mellin_eq a f hx hf hm (hc _ hx)]
    simp_rw [signed_kernel hX,integral_const_mul]
    rw [mellinInv,mul_smul_comm]
  · simp [sift,hp]

end SarnakK.Hecke
