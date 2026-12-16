module

public import SarnakK.CharBridgeArchUnit

/-! # Locating the possible pole from the common radial direction -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


open InfinitePlace.Completion NormedSpace

private theorem exp_scalar (r : ℝ) : exp (r • (1:V)) = Real.exp r • (1:V) := by
  have hc : Continuous (algebraMap ℝ V) := by
    change Continuous (fun a : ℝ => algebraMap ℝ V a)
    simp_rw [Algebra.algebraMap_eq_smul_one]
    exact continuous_id.smul continuous_const
  simpa only [← Real.exp_eq_exp_ℝ, Algebra.algebraMap_eq_smul_one] using
    (map_exp (algebraMap ℝ V) hc r).symm

private theorem flow_norm (r : ℝ) : ‖(flowUnit (1:V) r).val.val.1‖ = (Real.exp r)^dK := by
  let x := (flowUnit (1:V) r).val.val.1
  have h : InfiniteAdeleRing.ringEquiv_mixedSpace K x = Real.exp r • (1:V) :=
    (flowUnit_projection (1:V) r).trans (exp_scalar r)
  have he (v : InfinitePlace K) : ‖x v‖ = Real.exp r := by
    by_cases hv : v.IsReal
    · have ha := congrArg (fun z : V => z.1 ⟨v,hv⟩) h
      change extensionEmbeddingOfIsReal hv (x v) = Real.exp r • (1:ℝ) at ha
      rw [← (isometry_extensionEmbeddingOfIsReal hv).norm_map_of_map_zero (map_zero _) _,ha,
        smul_eq_mul,mul_one, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    have ha := congrArg (fun z : V => z.2 ⟨v,InfinitePlace.not_isReal_iff_isComplex.mp hv⟩) h
    change extensionEmbedding v (x v) = Real.exp r • (1:ℂ) at ha
    rw [← (isometry_extensionEmbedding v).norm_map_of_map_zero (map_zero _) _,ha,
      _root_.norm_smul,norm_one,mul_one, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  change ‖x‖ = _
  rw [InfiniteAdeleRing.norm_def, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  simp only [he]

theorem IdelicPower.bound {χ : HeckeCharacter K} {t M : ℝ} {b : ℕ} {φ : V → ℂ}
    (h : IdelicPower χ t) (hr : MatchesRay b φ χ) (hM : ArchHeight φ M) : |t| ≤ M := by
  have hf : HasFrequency χ 1 (-(dK:ℝ)*t) := by
    intro r
    have h₀ : ‖(flowUnit (1:V) r).val.val.2‖ = 1 := by
      refine (NumberField.FiniteAdeleRing.norm_eq_finprod_of_unit
        (1 : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ)).trans ?_
      change (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), ‖(1:v.adicCompletion K)‖) = 1
      simp
    rw [h,h₀,mul_one,flow_norm,Real.log_pow,Real.log_exp]
    congr 1
    ring
  have h₁ : ‖(1 : V)‖ ≤ 1 := by
    rw [Prod.norm_def]
    exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simp))
      ((pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by simp))
  have he := hf.bound h₁ hr hM
  rw [abs_mul,abs_neg, Nat.abs_cast] at he
  have hd : (1:ℝ) ≤ dK := by exact_mod_cast (show 1 ≤ dK from Module.finrank_pos)
  exact (le_mul_of_one_le_left (abs_nonneg _) hd).trans he

end SarnakK.Hecke