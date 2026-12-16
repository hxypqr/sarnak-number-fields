module

public import SarnakK.CharBridgeLogBlend

/-! # Exact removal of the prime logarithm by the smooth dyadic test -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter

theorem logScale_large (d : ℕ) (hd : 0 < d) : ∀ᶠ u : ℕ in atTop,
    max 1 (2*Real.log ((2:ℝ)^d)) ≤ Real.log (((2:ℝ)^u)^d) :=
  ((Real.tendsto_log_atTop.comp (tendsto_pow_atTop hd.ne')).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2))).eventually
      (eventually_ge_atTop _)

theorem blend_cancel {u : ℕ}
    (hu : max 1 (2*Real.log ((2:ℝ)^dK)) ≤ Real.log (((2:ℝ)^u)^dK))
    {z : V} (hz : z ∈ mixedBand K 2) :
    Real.log ((((2:ℝ)^u)^dK) * mixedEmbedding.norm z) *
      (logScale dK u * safeInv (1 + logScale dK u * bandLog z)) = 1 := by
  have hn := (mixedBand_norm (by norm_num : (0:ℝ) < 2) hz).1
  have hn' := (by positivity : 0 < ((2:ℝ)⁻¹)^dK).trans_le hn
  rw [inv_pow] at hn
  have hl := Real.log_le_log (by positivity) hn
  rw [Real.log_inv] at hl
  have h₁ := (le_max_left _ _).trans hu
  have h₂ := (le_max_right _ _).trans hu
  have hpos := zero_lt_one.trans_le h₁
  rw [bandLog_eq hz,logScale,max_eq_right h₁,Real.log_mul (by positivity) hn'.ne',
    show (Real.log (((2:ℝ)^u)^dK))⁻¹ * Real.log (mixedEmbedding.norm z) =
      Real.log (mixedEmbedding.norm z) / Real.log (((2:ℝ)^u)^dK) by rw [div_eq_inv_mul]]
  have hc : 1/2 ≤ 1 + Real.log (mixedEmbedding.norm z) / Real.log (((2:ℝ)^u)^dK) := by
    rw [← sub_le_iff_le_add',le_div_iff₀ hpos]
    linarith
  rw [safeInv_eq hc,← mul_assoc,mul_inv_eq_one₀ (by linarith : 1 +
    Real.log (mixedEmbedding.norm z) / Real.log (((2:ℝ)^u)^dK) ≠ 0)]
  rw [add_mul,mul_inv_cancel₀ hpos.ne',div_eq_mul_inv]

theorem logWeight_eq (A : BallSupply K) {u : ℕ}
    (hu : max 1 (2*Real.log ((2:ℝ)^dK)) ≤ Real.log (((2:ℝ)^u)^dK))
    {q : 𝓞 K} (hq : q ∈ A.T (2^u)) :
    (Real.log (Ideal.absNorm (Ideal.span {q}) : ℝ) : ℂ) *
      stripTest A u (((2:ℝ)^u)⁻¹ • arch K q) =
    (smoothWeight (stripBump A u) u q : ℂ) := by
  let z := ((2:ℝ)^u)⁻¹ • arch K q
  have hz : z ∈ mixedBand K 2 := by
    have hh := (A.full _ _).mp hq |>.2.2
    push_cast at hh
    have hh' := A.inside hh
    exact fun v => ⟨by rw [← one_div]; exact (hh' v).1.le,(hh' v).2.le⟩
  have he := blend_cancel hu hz
  have hn : ((2:ℝ)^u)^dK * mixedEmbedding.norm z =
      (Ideal.absNorm (Ideal.span {q}) : ℝ) := by
    unfold z
    rw [norm_arch_scale (by positivity : 0 < (2:ℝ)^u),mul_div_cancel₀ _ (by positivity)]
  rw [hn] at he
  unfold smoothWeight
  rw [Nat.cast_pow,Nat.cast_ofNat]
  change _ * logBlend A u z = (windowBump (stripBump A u) z:ℂ)
  rw [logBlend,Complex.real_smul,mul_one,← Complex.ofReal_mul,mul_left_comm,he,mul_one]

end SarnakK.PrimeTransfer