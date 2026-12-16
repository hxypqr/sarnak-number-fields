module

public import SarnakK.HeckeDistant

/-! # Norm twists shift the Dedekind pole vertically -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter Topology

variable {K : Type} [Field K] [NumberField K] {χ : HeckeCharacter K}

theorem Regularized.norm_eq_zeta (D : Regularized χ)
    (t : ℝ)
    (h : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → coeff χ J = (Ideal.absNorm J : ℂ) ^ ((t:ℂ) * Complex.I)) (s : ℂ) (hs : 1 < s.re) :
    D.f (s + (t:ℂ) * Complex.I) = dedekindZeta K s := by
  have hn : s ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hs
    exact (not_lt_of_ge zero_le_one) hs
  have ha : HasSum (fun J : Ideal (𝓞 K) => (Ideal.absNorm J : ℂ) ^ (-s)) (D.f (s + (t:ℂ) * Complex.I)) := by
    have hst : 1 < (s + (t:ℂ) * Complex.I).re := by simpa using hs
    have ht : s + (t:ℂ) * Complex.I ≠ 0 := by
      intro he
      rw [he,Complex.zero_re] at hst
      linarith
    refine (D.series _ hst).congr_fun ?_
    intro J
    by_cases hJ : J = ⊥
    · rw [Ideal.absNorm_eq_zero_iff.mpr hJ, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hn), Complex.zero_cpow (neg_ne_zero.mpr ht),
        mul_zero]
    · have hN : (Ideal.absNorm J : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hJ)
      rw [h J hJ, ← Complex.cpow_add _ _ hN]
      congr 1
      ring
  rw [← (ha.tsum_fiberwise (fun J => Ideal.absNorm J)).tsum_eq]
  unfold dedekindZeta LSeries
  refine tsum_congr fun n => ?_
  have he (J : {J : Ideal (𝓞 K) // Ideal.absNorm J = n}) : Ideal.absNorm J.val = n := J.property
  change (∑' J : {J : Ideal (𝓞 K) // Ideal.absNorm J = n}, (Ideal.absNorm J.val : ℂ) ^ (-s)) =
    LSeries.term (fun m => (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = m} : ℂ)) s n
  simp_rw [he]
  rw [tsum_const, nsmul_eq_mul, LSeries.term_of_ne_zero' hn, Complex.cpow_neg, div_eq_mul_inv]

theorem Regularized.norm_pole (D : Regularized χ)
    (t : ℝ)
    (h : ∀ J : Ideal (𝓞 K), J ≠ ⊥ → coeff χ J = (Ideal.absNorm J : ℂ) ^ ((t:ℂ) * Complex.I)) :
    D.pole = some (1 + (t:ℂ) * Complex.I) := by
  have hι : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 ((1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.continuousWithinAt
  rw [Complex.ofReal_one] at hι
  have hs : Tendsto (fun x : ℝ => (x : ℂ) - 1) (𝓝[>] 1) (𝓝 0) := by
    simpa only [sub_self] using hι.sub_const 1
  have hz : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * dedekindZeta K x) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  have hp : Continuous (poleFactor D.pole) := by
    cases D.pole with
    | none => exact continuous_const
    | some p => exact continuous_id.sub continuous_const
  have hι' := hι.add_const ((t:ℂ) * Complex.I)
  have he : (dedekindZeta_residue K : ℂ) * poleFactor D.pole (1 + (t:ℂ) * Complex.I) =
      0 * D.F (1 + (t:ℂ) * Complex.I) := by
    refine tendsto_nhds_unique (hz.mul (hp.continuousAt.tendsto.comp hι'))
      ((hs.mul (D.entire.continuous.continuousAt.tendsto.comp hι')).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hxr : 1 < (x : ℂ).re := hx
    have hxt : 1 < ((x:ℂ) + (t:ℂ) * Complex.I).re := by simpa using hxr
    simp only [Function.comp_apply, D.normalized _ hxt, D.norm_eq_zeta t h _ hxr, mul_assoc]
  rw [zero_mul] at he
  have hzero := (mul_eq_zero.mp he).resolve_left
    (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K))
  cases hopt : D.pole with
  | none =>
    rw [hopt, poleFactor] at hzero
    exact (one_ne_zero hzero).elim
  | some p =>
    rw [hopt, poleFactor] at hzero
    rw [← sub_eq_zero.mp hzero]

end SarnakK.Hecke
