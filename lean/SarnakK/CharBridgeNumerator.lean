module

public import SarnakK.CharBridgeProduct

/-! # Absolute convergence of the squared numerator on the zero-free region -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField

variable {K : Type} [Field K] [NumberField K]

def squareMajorant (K : Type) [Field K] [NumberField K] :=
  ∑' J, ‖idealTerm (1 : HeckeCharacter K) (7/4) J‖

theorem squareMajorant_nonneg (K : Type) [Field K] [NumberField K] :
    0 ≤ squareMajorant K := tsum_nonneg (fun _ => norm_nonneg _)

theorem idealTerm_diff (χ : HeckeCharacter K) (J : Ideal (𝓞 K)) :
    Differentiable ℂ (fun s => idealTerm χ s J) := by
  by_cases h : J = ⊥
  · simp only [h,idealTerm_bot]
    exact differentiable_const _
  have hn : (Ideal.absNorm J : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp h)
  exact (differentiable_id.neg.const_cpow (Or.inl hn)).const_mul _

theorem square_dominated (χ : HeckeCharacter K) (J : Ideal (𝓞 K)) {s : ℂ}
    (hs : 7/8 < s.re) : ‖(idealTerm χ s J)^2‖ ≤ ‖idealTerm (1 : HeckeCharacter K) (7/4) J‖ := by
  by_cases h : J = ⊥
  · simp [h,idealTerm_bot]
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h)
  rw [norm_pow,idealTerm,idealTerm,norm_mul,norm_mul,coeff_one J h,norm_one,one_mul,
    Complex.norm_natCast_cpow_of_pos hn,Complex.norm_natCast_cpow_of_pos hn,
    mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  have hc : ‖coeff χ J‖^2 ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (coeff_norm_le_one χ J)
  refine (mul_le_of_le_one_left (by positivity) hc).trans ?_
  apply Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn)
  norm_num
  linarith

private theorem square_bound_summable (H : Hypothesis K) :
    Summable (fun J => ‖idealTerm (1 : HeckeCharacter K) (7/4) J‖) := by
  obtain ⟨D⟩ := regularize H (1 : HeckeCharacter K)
  exact (D.series (7/4) (by norm_num)).summable.norm

theorem squareSeries_bound (H : Hypothesis K) (χ : HeckeCharacter K) {s : ℂ}
    (hs : 7/8 < s.re) : ‖squareSeries χ s‖ ≤ squareMajorant K := by
  have h := square_bound_summable H
  have hd := fun J => square_dominated χ J hs
  have ha : Summable (fun J => (idealTerm χ s J)^2) := h.of_norm_bounded hd
  exact (norm_tsum_le_tsum_norm ha.norm).trans (ha.norm.tsum_le_tsum hd h)

theorem squareSeries_diff (H : Hypothesis K) (χ : HeckeCharacter K) {s : ℂ}
    (hs : 7/8 < s.re) : DifferentiableAt ℂ (squareSeries χ) s := by
  let U := {z : ℂ | 7/8 < z.re}
  have ho : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h : DifferentiableOn ℂ (squareSeries χ) U :=
    Complex.differentiableOn_tsum_of_summable_norm
      (F := fun J z => (idealTerm χ z J)^2) (square_bound_summable H)
      (fun J => ((idealTerm_diff χ J).pow _).differentiableOn) ho
      (fun J _ hz => square_dominated χ J hz)
  exact h.differentiableAt (ho.mem_nhds hs)

end SarnakK.Hecke
