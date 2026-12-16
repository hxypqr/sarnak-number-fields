module

public import SarnakK.CharBridgeGammaProfile

/-! # The dual Gamma product on the left edge -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


namespace InfinityType
open Complex
open scoped ComplexConjugate

def dual (P : InfinityType K) : InfinityType K := ⟨-P.τ,-P.m⟩

theorem dual_profile (P : InfinityType K) {s : ℂ} (hs : s.re = -3/2) :
    P.dual.profile (1-s) = conj (P.profile (s+4)) := by
  have he : (1-s) = conj (s+4) := by
    apply Complex.ext <;> simp
    linarith
  rw [profile,profile,map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  have ha : P.dual.argument v (1-s) = conj (P.argument v (s+4)) := by
    simp only [he,argument,offset,dual,Pi.neg_apply,Int.natAbs_neg,map_add,map_mul,
      Complex.conj_ofReal,Complex.conj_I,ofReal_neg,neg_mul,mul_neg]
  unfold factor
  rw [ha]
  split <;> simp only [Gammaℝ_conj,Gammaℂ_conj]

theorem left_edge (P : InfinityType K) {M Q A : ℝ} (h : P.Bounded M)
    (hQ : 0 < Q) {ε : ℂ} (hε : ‖ε‖ = 1) {s : ℂ} (hs : s.re = -3/2)
    {z : ℂ} (hz : ‖z‖ ≤ A) :
    ‖((P.profile s)⁻¹ * P.dual.profile (1-s) * z) / (ε * (Q:ℂ)^(s-1/2))‖ ≤
      (2*(3+M+|s.im|))^(2*dK) * A * Q^2 := by
  have he : (s-1/2).re = -(2:ℝ) := by simp [hs]; norm_num
  rw [norm_div,norm_mul,norm_mul,norm_mul,norm_inv,hε,one_mul,
    norm_cpow_eq_rpow_re_of_pos hQ,he,Real.rpow_neg hQ.le,Real.rpow_two,div_inv_eq_mul,
    P.dual_profile hs,norm_conj,mul_comm (‖P.profile s‖⁻¹),← div_eq_mul_inv,← norm_div]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (h.profile_le hs) hz (norm_nonneg _)
      ((norm_nonneg _).trans (h.profile_le hs))) (sq_nonneg _)

end InfinityType

end SarnakK.Hecke