module

public import SarnakK.RowBridgeControl
public import SarnakK.TimedBalance
public import SarnakK.DyadicSupport

/-!
# Uniform lower bounds for the time maps of dyadic prime generators
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)
open Frequency

theorem arch_norm_le {x : mixedEmbedding.mixedSpace K} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ v, mixedEmbedding.normAtPlace v x ≤ C) : ‖x‖ ≤ C := by
  rw [Prod.norm_def,max_le_iff]
  constructor
  · rw [pi_norm_le_iff_of_nonneg hc]
    intro w
    have hw := h w.val
    rw [mixedEmbedding.normAtPlace_apply_of_isReal w.property] at hw
    exact hw
  · rw [pi_norm_le_iff_of_nonneg hc]
    intro w
    have hw := h w.val
    rw [mixedEmbedding.normAtPlace_apply_of_isComplex w.property] at hw
    exact hw

theorem arch_partner {a b : 𝓞 K} {m n : ℕ} (hn : 0 < n)
    (ha : (n : ℝ)⁻¹ • arch K a ∈ dyadicWindow K) (he : (m : 𝓞 K) = b * a) :
    ‖arch K b‖ ≤ 2 * m / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hb : arch K b * arch K a = (m : ℝ) • (1 : mixedEmbedding.mixedSpace K) := by
    rw [← map_mul,← he,map_natCast,Nat.cast_smul_eq_nsmul,nsmul_eq_mul,mul_one]
  refine arch_norm_le (by positivity) fun v => ?_
  have h := congrArg (mixedEmbedding.normAtPlace v) hb
  rw [map_mul,mixedEmbedding.normAtPlace_smul,map_one,abs_of_nonneg (Nat.cast_nonneg _),mul_one] at h
  have ht : 1 / (2:ℝ) ≤ mixedEmbedding.normAtPlace v ((n : ℝ)⁻¹ • arch K a) := (ha v).1.le
  rw [mixedEmbedding.normAtPlace_smul,abs_of_pos (inv_pos.mpr hn'),← div_eq_inv_mul,
    le_div_iff₀ hn'] at ht
  rw [le_div_iff₀ hn']
  have hm : 0 ≤ mixedEmbedding.normAtPlace v (arch K b) := by
    rw [mixedEmbedding.normAtPlace,MonoidWithZeroHom.coe_mk,ZeroHom.coe_mk]
    split <;> exact norm_nonneg _
  linarith only [h,mul_le_mul_of_nonneg_left ht hm]

set_option maxHeartbeats 1400000 in
theorem dyadic_inverse_bound (T : mixedEmbedding.mixedSpace K →L[ℝ] (E →L[ℝ] E))
    (hT : ∀ p : 𝓞 K, T (arch K p) = timeMul e p)
    {n : ℕ} (hn : 0 < n) {a : 𝓞 K} (ha : a ≠ 0)
    (hw : (n : ℝ)⁻¹ • arch K a ∈ dyadicWindow K) (x : E) :
    (n : ℝ) * ‖x‖ ≤ 2 * ‖T‖ * ‖timeMul e a x‖ := by
  let m := Ideal.absNorm (Ideal.span {a})
  have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero
    (mt Ideal.absNorm_eq_zero_iff.mp (mt Ideal.span_singleton_eq_bot.mp ha)))
  obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp (Ideal.absNorm_mem (Ideal.span {a}))
  have he : (m : 𝓞 K) = b * a := hb.trans (mul_comm _ _)
  have hc := arch_partner hn hw he
  have hmul : timeMul e b (timeMul e a x) = (m : ℝ) • x := by
    rw [← timeMul_mul,← he,timeMul_natCast]
  apply le_of_mul_le_mul_left _ hm
  calc
    _ = (n : ℝ) * ‖timeMul e b (timeMul e a x)‖ := by
      rw [hmul,norm_smul,Real.norm_of_nonneg hm.le,mul_left_comm]
    _ ≤ (n : ℝ) * (‖timeMul e b‖ * ‖timeMul e a x‖) :=
      mul_le_mul_of_nonneg_left ((timeMul e b).le_opNorm _) (by positivity)
    _ ≤ (n : ℝ) * (‖T‖ * (2*m/(n:ℝ)) * ‖timeMul e a x‖) := by
      rw [← hT b]
      gcongr
      exact (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))
    _ = _ := by field_simp

end SarnakK.OrdinaryLaw
