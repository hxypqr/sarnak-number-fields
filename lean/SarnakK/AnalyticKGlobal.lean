module

public import SarnakK.AnalyticKUpper

/-!
# Extending a central strip bound to the whole plane

Absolute convergence bounds the ideal series on the right. The Gaussian
estimate handles the Gamma factors, and reflection controls the left.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField InfinitePlace
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem unconditional_right_bound (K : Type) [Field K] [NumberField K] :
    ∃ A : ℝ, 1 ≤ A ∧ RightBound K A := by
  let f := idealTerm (1 : HeckeCharacter K) (5/4)
  have hf : Summable f := ideal_term_summable _ (by norm_num)
  refine ⟨max 1 (∑' J, ‖f J‖),le_max_left _ _,fun χ z hz => ?_⟩
  have hh := ideal_term_summable χ (s:=z) (by linarith)
  refine (norm_tsum_le_tsum_norm hh.norm).trans
    (le_trans (hh.norm.tsum_le_tsum ?_ hf.norm) (le_max_right _ _))
  intro J
  unfold f
  by_cases hj : J = ⊥
  · simp [hj,idealTerm_bot]
  have hp := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hj)
  have hn : (1:ℝ) ≤ Ideal.absNorm J := by exact_mod_cast hp
  rw [idealTerm,idealTerm,norm_mul,norm_mul,norm_natCast_cpow_of_pos hp,norm_natCast_cpow_of_pos hp]
  refine mul_le_mul (coeff_le_trivial _ _) (Real.rpow_le_rpow_of_exponent_le hn ?_)
    (by positivity) (norm_nonneg _)
  simpa using hz

theorem rightQuadratic_zeta (K : Type) [Field K] [NumberField K] :
    RightQuadratic (dedekindZeta K) := by
  obtain ⟨A,hA,h⟩ := unconditional_right_bound K
  refine .bounded (zero_le_one.trans hA) (fun s hs => ?_)
  have he := ((trivial_idelic K).series_zeta s (by linarith)).tsum_eq
  simp only [ofReal_zero,zero_mul,sub_zero] at he
  rw [← he]
  exact h (1 : HeckeCharacter K) s (by linarith)

theorem rightQuadratic_poles : RightQuadratic (fun z : ℂ => z * (z-1)) := by
  refine ⟨1,zero_le_one,fun z _ => ?_⟩
  have h : ‖z-1‖ ≤ 1 + ‖z‖ := by simpa [add_comm] using norm_sub_le z 1
  rw [norm_mul,one_mul]
  refine (mul_le_mul (by linarith : ‖z‖ ≤ 1+‖z‖) h (norm_nonneg _) (by positivity)).trans ?_
  rw [← sq]
  linarith [Real.add_one_le_exp ((1+‖z‖)^2)]

theorem rightQuadratic_discr (K : Type) [Field K] [NumberField K] :
    RightQuadratic (fun z : ℂ => ((discr K).natAbs:ℂ)^(z/2)) := by
  have hp : (0:ℝ) < (discr K).natAbs := Nat.cast_pos.mpr (Int.natAbs_pos.mpr (discr_ne_zero K))
  obtain ⟨A,hA,h⟩ := QuadraticOrder.half_power hp
  exact ⟨A,hA,fun z _ => by simpa only [ofReal_natCast] using h z⟩

theorem rightQuadratic_normalizedDedekind (K : Type) [Field K] [NumberField K] :
    RightQuadratic (normalizedDedekind K) := by
  have h := (((rightQuadratic_poles.mul (rightQuadratic_discr K)).mul
    (rightQuadratic_gammaR.pow (nrRealPlaces K))).mul
    (rightQuadratic_gammaC.pow (nrComplexPlaces K))).mul (rightQuadratic_zeta K)
  obtain ⟨A,hA,k⟩ := h
  exact ⟨A,hA,fun z hz => (normalizedDedekind_eq K z (by linarith)).symm ▸ k z hz⟩

theorem normalizedDedekind_order {Ξ : ℂ → ℂ}
    (he : ∀ s : ℂ, 1 < s.re → Ξ s = normalizedDedekind K s)
    (hr : ∀ s, Ξ (1-s) = Ξ s) (hg : QuadraticStrip Ξ) : QuadraticOrder Ξ := by
  obtain ⟨C,hC,h⟩ := rightQuadratic_normalizedDedekind K
  obtain ⟨A,B,hA,hB,k⟩ := hg
  let D := A + B + 4*C
  have hp : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hp,fun z => ?_⟩
  by_cases hx : 2 ≤ z.re
  · rw [he z (by linarith)]
    exact (h z hx).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (by unfold D; linarith) (sq_nonneg _)))
  by_cases hy : 2 ≤ (1-z).re
  · rw [← hr z,he _ (by linarith)]
    refine (h (1-z) hy).trans (Real.exp_le_exp.mpr ?_)
    have hu : 1+‖1-z‖ ≤ 2*(1+‖z‖) := by
      have hv := norm_sub_le 1 z
      rw [norm_one] at hv
      linarith [norm_nonneg z]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2) hC).trans ?_
    rw [mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by unfold D; linarith) (sq_nonneg _)
  rw [sub_re,one_re] at hy
  refine (k z ⟨by linarith,by linarith⟩).trans ?_
  have hk : (1:ℝ) ≤ (1+‖z‖)^2 := one_le_pow₀ (by simp)
  have hm : (1 + |z.im|)^2 ≤ (1+‖z‖)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith [abs_im_le_norm z]) 2
  refine (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp A] : A ≤ Real.exp A)
    (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  unfold D
  nlinarith [mul_le_mul_of_nonneg_left hm hB]

end SarnakK.Hecke
