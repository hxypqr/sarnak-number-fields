module

public import SarnakK.HeckeDerivative
public import SarnakK.IdealDivisorLog

/-!
# Absolute convergence of the logarithmic derivative on Re s > 1

Sum first over the prime powers dividing each ideal. Taking norms gives
the same row identity with |χ(J)|, justifying Fubini. Each column is a
multiple of the original Dirichlet series by cancellation of ideals.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

def powerTerm (χ : HeckeCharacter K) (s : ℂ) (q : PrimeIndex K) :=
  (powerLog q : ℂ) * idealTerm χ s (powerIdeal q)

private theorem column_sum (D : Regularized χ) (s : ℂ) (hs : 1 < s.re) (q : PrimeIndex K) :
    HasSum (fun J : Ideal (𝓞 K) => (divisorLog J q : ℂ) * idealTerm χ s J)
      (powerTerm χ s q * D.f s) := by
  have hd : powerIdeal q ≠ 0 := pow_ne_zero _ q.1.ne_bot
  have hi : Function.Injective (fun L : Ideal (𝓞 K) => powerIdeal q * L) :=
    fun _ _ h => mul_left_cancel₀ hd h
  refine (hi.hasSum_iff (f := fun J => (divisorLog J q : ℂ) * idealTerm χ s J) ?_).mp ?_
  · intro J hJ
    have hnd : ¬ powerIdeal q ∣ J := by
      rintro ⟨L,hL⟩
      exact hJ ⟨L,hL.symm⟩
    rw [divisorLog, ite_eq_right hnd, Complex.ofReal_zero, zero_mul]
  · have h : HasSum (idealTerm χ s) (D.f s) := D.series s hs
    refine (h.mul_left (powerTerm χ s q)).congr_fun ?_
    intro L
    rw [Function.comp_apply, divisorLog, ite_eq_left (dvd_mul_right _ _),
      idealTerm_mul, powerTerm, mul_assoc]

theorem Regularized.prime_power_series (D : Regularized χ) (s : ℂ) (hs : 1 < s.re) :
    HasSum (powerTerm χ s) (-logDeriv D.f s) := by
  let F : Ideal (𝓞 K) × PrimeIndex K → ℂ :=
    fun x => (divisorLog x.1 x.2 : ℂ) * idealTerm χ s x.1
  let G := fun J : Ideal (𝓞 K) => (Real.log (Ideal.absNorm J : ℝ) : ℂ) * idealTerm χ s J
  have hg : HasSum G (-deriv D.f s) := D.deriv_series s hs
  have hrow (J) : HasSum (fun q => F (J,q)) (G J) := by
    by_cases hz : J = ⊥
    · simp [hz, F, G, idealTerm_bot]
    exact (Complex.hasSum_ofReal.mpr (sum_divisorLog hz)).mul_right (idealTerm χ s J)
  have hnorm (J) : HasSum (fun q => ‖F (J,q)‖) ‖G J‖ := by
    by_cases hz : J = ⊥
    · simp [hz, F, G, idealTerm_bot]
    have hn : 0 ≤ Real.log (Ideal.absNorm J : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
        (mt Ideal.absNorm_eq_zero_iff.mp hz)))
    simp only [F, G, norm_mul, Complex.norm_of_nonneg (divisorLog_nonneg J _),
      Complex.norm_of_nonneg hn]
    exact (sum_divisorLog hz).mul_right ‖idealTerm χ s J‖
  have hF : Summable F := by
    apply Summable.of_norm
    refine (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mpr
      ⟨fun J => (hnorm J).summable, ?_⟩
    simp_rw [(hnorm _).tsum_eq]
    exact hg.summable.norm
  have ha := hF.hasSum
  rw [(ha.prod_fiberwise hrow).unique hg] at ha
  have hb : HasSum (fun x : PrimeIndex K × Ideal (𝓞 K) => F (x.2,x.1)) (-deriv D.f s) :=
    (Equiv.prodComm _ _).hasSum_iff.mpr ha
  have hc := hb.prod_fiberwise (g := fun q => powerTerm χ s q * D.f s) (column_sum D s hs)
  simpa only [div_eq_mul_inv, mul_assoc, mul_inv_cancel₀ (D.nonzero s hs), mul_one, neg_mul,
    logDeriv_apply] using hc.div_const (D.f s)

end SarnakK.Hecke
