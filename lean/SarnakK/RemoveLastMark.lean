module

public import SarnakK.LowerCancellation

/-!
# Removing the second mark on the smaller annulus

The cost of the mark is measured on the output set of the lowering
operator. It suffices to control the first centered square on this set.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

theorem remove_last_mark (P S : Finset (𝓞 K)) (W F : 𝓞 K → ℂ)
    {B η : ℝ} (hB : 0 ≤ B) (he : 0 ≤ η) (hF : ∀ n, ‖F n‖ ≤ 1)
    (hone : harmonicMoment S (fun _ => 1) ≤ B ^ 2)
    (herr : harmonicMoment S (fun n => W n - 1) ≤ η ^ 2) :
    ‖harmonic S (level P W 0) F -
      harmonic S (fun n => (weight .liouville n : ℂ)) F‖ ≤ η * B := by
  let g (n : 𝓞 K) := (weight .liouville n : ℂ) * F n
  have hg : harmonicMoment S g ≤ B ^ 2 := by
    refine le_trans ?_ hone
    unfold harmonicMoment
    refine Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (norm_nonneg _)
    unfold g
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (abs_weight_le_one _ _)).trans (hF n)
  have hid : harmonic S (level P W 0) F -
      harmonic S (fun n => (weight .liouville n : ℂ)) F =
      harmonic S (fun n => W n - 1) g := by
    unfold harmonic
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [level, orderedMass, mul_one, ← sub_div]
    unfold g
    ring
  rw [hid]
  have hnn : 0 ≤ harmonicMoment S g :=
    Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (norm_nonneg _)
  apply le_of_sq_le_sq _ (mul_nonneg he hB)
  rw [mul_pow]
  exact (harmonic_sq_le S _ g).trans (mul_le_mul herr hg hnn (sq_nonneg _))

end SarnakK.PrimeTransfer
