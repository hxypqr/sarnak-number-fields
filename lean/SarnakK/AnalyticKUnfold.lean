module

public import SarnakK.AnalyticKProfile

/-! # Absolute unfolding and uniform control of the theta series -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Set MeasureTheory Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private theorem countable_ideal (K : Type) [Field K] [NumberField K] :
    Countable (Ideal (𝓞 K)) := by
  apply Set.countable_univ_iff.mp
  refine (Set.countable_iUnion (fun n : ℕ =>
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) n).countable)).mono ?_
  intro J _
  exact Set.mem_iUnion.mpr ⟨Ideal.absNorm J,le_refl (Ideal.absNorm J)⟩

theorem translated_integral {ι : Type} [Countable ι] {a : ι → ℂ} (ha : Summable a)
    (d : ι → ℝ) {F : ℝ → ℂ} (hF : Integrable F) :
    (∫ x : ℝ, ∑' i, a i * F (x + d i)) = (∑' i, a i) * ∫ y, F y := by
  have hi : ∀ i, Integrable (fun x => a i * F (x+d i)) :=
    fun i => (hF.comp_add_right (d i)).const_mul (a i)
  have hs : Summable (fun i => ∫ x, ‖a i * F (x+d i)‖) := by
    refine (ha.norm.mul_right (∫ x, ‖F x‖)).congr fun i => ?_
    simp_rw [norm_mul,integral_const_mul]
    rw [integral_add_right_eq_self (fun x => ‖F x‖)]
  rw [← (hasSum_integral_of_summable_integral_norm hi hs).tsum_eq,← tsum_mul_right]
  refine tsum_congr fun i => ?_
  rw [integral_const_mul,integral_add_right_eq_self]

theorem translated_uniform {ι : Type} {a : ι → ℂ} (ha : Summable a)
    (d : ι → ℝ) {F : ℝ → ℂ} (hF : Continuous F)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖F x‖ ≤ B) :
    Continuous (fun x => ∑' i, a i * F (x+d i)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖∑' i, a i * F (x+d i)‖ ≤ C := by
  have hm (i : ι) (x : ℝ) : ‖a i * F (x+d i)‖ ≤ ‖a i‖*B := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  have hs := ha.norm.mul_right B
  refine ⟨continuous_tsum (fun i => continuous_const.mul (hF.comp
    (continuous_id.add_const _))) hs hm, ∑' i, ‖a i‖*B,
    tsum_nonneg (fun i => by positivity),fun x => ?_⟩
  have ht := hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hm i x)
  exact (norm_tsum_le_tsum_norm ht).trans (ht.tsum_le_tsum (fun i => hm i x) hs)

theorem idealHeat_integral (χ : HeckeCharacter K) (P : InfinityType K) {q : ℝ} (hq : 0 < q)
    {s : ℂ} (hs : 1 < s.re) :
    (∫ x : ℝ, mellinTilt s (idealHeat χ P q) x) =
      (q:ℂ)^(s/2) * P.profile s * (∑' J, idealTerm χ s J) := by
  let _ : Countable (Ideal (𝓞 K)) := countable_ideal K
  have h := P.heat_moment (zero_lt_one.trans hs)
  simp_rw [idealHeat_tilt χ P hq s]
  rw [translated_integral (idealHeat_amplitudes χ q hs) _ h.integrable,h.value,tsum_mul_left]
  ring

theorem idealHeat_uniform (χ : HeckeCharacter K) (P : InfinityType K) {q : ℝ} (hq : 0 < q)
    {s : ℂ} (hs : 1 < s.re) :
    Continuous (mellinTilt s (idealHeat χ P q)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖mellinTilt s (idealHeat χ P q) x‖ ≤ C := by
  have h := P.heat_moment (zero_lt_one.trans hs)
  obtain ⟨B,hB,hb⟩ := h.bounded
  rw [show mellinTilt s (idealHeat χ P q) = _ from funext (idealHeat_tilt χ P hq s)]
  exact translated_uniform (idealHeat_amplitudes χ q hs) _ h.continuous hB hb

theorem idealHeat_continuous (χ : HeckeCharacter K) (P : InfinityType K)
    {q : ℝ} (hq : 0 < q) : Continuous (idealHeat χ P q) := by
  have h := (idealHeat_uniform χ P hq (s:=2) (by norm_num)).1
  have he : idealHeat χ P q =
      (fun x : ℝ => mellinTilt 2 (idealHeat χ P q) x / exp (2*x)) := by
    funext x
    exact (mul_div_cancel_left₀ _ (exp_ne_zero _)).symm
  rw [he]
  exact h.div (by fun_prop) (fun x => exp_ne_zero _)

end SarnakK.Hecke
