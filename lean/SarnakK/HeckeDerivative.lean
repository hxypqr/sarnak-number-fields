module

public import SarnakK.HeckeRegular

/-!
# Termwise differentiation on the ideal index set

Use absolute convergence slightly to the left of the given point.
No grouping by equal norms is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex Filter Topology UniqueFactorizationMonoid
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

def idealTerm (χ : HeckeCharacter K) (s : ℂ) (J : Ideal (𝓞 K)) : ℂ :=
  coeff χ J * (Ideal.absNorm J : ℂ) ^ (-s)

theorem idealTerm_bot (χ : HeckeCharacter K) (s : ℂ) :
    idealTerm χ s ⊥ = 0 := by
  simp [idealTerm, coeff]

theorem coeff_mul (χ : HeckeCharacter K) (J L : Ideal (𝓞 K)) :
    coeff χ (J * L) = coeff χ J * coeff χ L := by
  have hz : coeff χ 0 = 0 := by change coeff χ ⊥ = 0; simp [coeff]
  by_cases hJ : J = 0
  · rw [hJ, zero_mul, hz, zero_mul]
  by_cases hL : L = 0
  · rw [hL, mul_zero, hz, mul_zero]
  have hJL := mul_ne_zero hJ hL
  rw [coeff, ite_eq_right (show J * L ≠ ⊥ from hJL), coeff, ite_eq_right (show J ≠ ⊥ from hJ),
    coeff, ite_eq_right (show L ≠ ⊥ from hL), normalizedFactors_mul hJ hL,
    Multiset.map_add, Multiset.prod_add]

theorem idealTerm_mul (χ : HeckeCharacter K) (s : ℂ) (J L : Ideal (𝓞 K)) :
    idealTerm χ s (J * L) = idealTerm χ s J * idealTerm χ s L := by
  rw [idealTerm, coeff_mul, map_mul, Nat.cast_mul, Complex.natCast_mul_natCast_cpow,
    idealTerm, idealTerm]
  ring

private theorem idealTerm_eq (χ : HeckeCharacter K) (s : ℂ) (J : Ideal (𝓞 K)) :
    idealTerm χ s J = LSeries.term (fun _ => coeff χ J) s (Ideal.absNorm J) := by
  by_cases hJ : J = ⊥
  · rw [hJ, idealTerm_bot, Ideal.absNorm_eq_zero_iff.mpr rfl, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hJ), idealTerm,
      Complex.cpow_neg, div_eq_mul_inv]

private theorem idealTerm_deriv (χ : HeckeCharacter K) (s : ℂ) (J : Ideal (𝓞 K)) :
    HasDerivAt (fun z => idealTerm χ z J)
      (-((Real.log (Ideal.absNorm J : ℝ) : ℂ) * idealTerm χ s J)) s := by
  simp_rw [idealTerm_eq, Complex.natCast_log]
  have h := LSeries.hasDerivAt_term (fun _ => coeff χ J) (Ideal.absNorm J) s
  simpa only [LSeries.term, LSeries.logMul, mul_div_assoc, mul_ite, mul_zero] using h

theorem Regularized.deriv_series (D : Regularized χ) (s : ℂ) (hs : 1 < s.re) :
    HasSum (fun J : Ideal (𝓞 K) =>
      (Real.log (Ideal.absNorm J : ℝ) : ℂ) * idealTerm χ s J) (-deriv D.f s) := by
  obtain ⟨x,hx,hxs⟩ := exists_between hs
  let U := {z : ℂ | x < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have h₀ : Summable (fun J => ‖idealTerm χ (x : ℂ) J‖) :=
    (D.series (x : ℂ) hx).summable.norm
  have h₁ (J) : DifferentiableOn ℂ (fun z => idealTerm χ z J) U :=
    fun z _ => (idealTerm_deriv χ z J).differentiableAt.differentiableWithinAt
  have h₂ (J) (z : ℂ) (hz : z ∈ U) : ‖idealTerm χ z J‖ ≤ ‖idealTerm χ (x : ℂ) J‖ := by
    rw [idealTerm_eq, idealTerm_eq]
    exact LSeries.norm_term_le_of_re_le_re (fun _ => coeff χ J) (s := (x : ℂ)) (s' := z)
      (show x ≤ z.re from (show x < z.re from hz).le) (Ideal.absNorm J)
  have he : (fun z => ∑' J, idealTerm χ z J) =ᶠ[𝓝 s] D.f := by
    filter_upwards [hU.mem_nhds (show s ∈ U from hxs)] with z hz
    exact (D.series z (hx.trans hz)).tsum_eq
  have h := Complex.hasSum_deriv_of_summable_norm h₀ h₁ hU h₂ (show s ∈ U from hxs)
  rw [he.deriv_eq] at h
  simp_rw [(idealTerm_deriv χ s _).deriv] at h
  simpa only [Pi.neg_apply, neg_neg] using h.neg

end SarnakK.Hecke
