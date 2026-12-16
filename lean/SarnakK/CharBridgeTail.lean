module

public import SarnakK.CharBridgeRanges

/-! # Compatibility of dyadic divisors and smoothing scales -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter

theorem range_tail {d : ℕ} (hd : 0 < d) {L M : ℝ} (hL : 0 < L) (hM : 0 < M)
    (a b B J R : ℕ) (hb : 1 < b) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      WindowRanges d R i u H L X M := by
  filter_upwards [low_gain d hd,log_room 1 B,
    eventually_ge_atTop (2:ℝ),eventually_ge_atTop (2*(4+2*(d:ℝ))),
    eventually_ge_atTop (10*M*(96*L)^(d+1)),
    Real.tendsto_log_atTop.eventually (eventually_gt_atTop ((8:ℝ)^a))] with X hg hs hx h₀ h₁ h₈
  intro i u H hw
  have hX : 0 < X := by linarith
  have ht : (1:ℝ) < 2 := by norm_num
  have hi : (8:ℝ) ≤ 2^i := by
    by_contra! h
    exact not_lt_of_ge ((hw.small_lower).trans (pow_le_pow_left₀ (by positivity) h.le a)) h₈
  have hp : 0 < (2:ℝ)^i := by positivity
  have hq : 0 < (2:ℝ)^u := by positivity
  have hlog : (2:ℝ)^i < Real.log X := lt_of_lt_of_le (by nlinarith) hw.small_upper
  have hu : (2:ℝ)^i < 2^u := hlog.trans_le
    ((le_self_pow₀ (by linarith : 1 ≤ Real.log X) (by omega : b ≠ 0)).trans hw.large_lower)
  have hY := hs _ hq hw.large_upper
  have hqX := (one_le_div hq).mp hY
  have hy : X/(2:ℝ)^u ≤ X :=
    div_le_self hX.le (one_le_pow₀ ht.le)
  obtain ⟨hp₁,hp₂,hp₃,hp₄⟩ := test_radius_bounds d R hx hM hL hp (hu.le.trans hqX)
    (div_pos hX hq) hy h₀ h₁
  have he : (2:ℝ)^u ≤ ((2:ℝ)^i)⁻¹*(H:ℝ) := by
    rw [← div_eq_inv_mul,le_div_iff₀ hp]
    exact (mul_le_mul_of_nonneg_left hu.le hq.le).trans
      ((sq _).symm.le.trans ((pow_le_pow_right₀ (one_le_pow₀ ht.le)
        (by decide : 2 ≤ 20)).trans hw.side_lower))
  refine ⟨hi,(pow_lt_pow_iff_right₀ ht).mp hu,hlog.le,hX,?_,?_,hg _ hp hlog.le,
    hp₁,hp₂,hp₃,?_⟩
  · push_cast
    exact hY
  · push_cast
    exact he
  · push_cast
    exact hp₄

theorem smooth_geometry {Y Q L X H p : ℝ}
    (hY : 1 ≤ Y) (hL : 1 < L) (hQ : Q*Y = X) (h : Q ≤ p⁻¹*H) :
    0 < smoothRadius L Y ∧ smoothRadius L Y ≤ 1/2 ∧
    6*(2*(4*L))*Y*smoothRadius L Y < 1 ∧
    6*(2*(2*(4*L)))*X*smoothRadius L Y ≤ p⁻¹*H := by
  have hy := zero_lt_one.trans_le hY
  have hl := zero_lt_one.trans hL
  unfold smoothRadius
  have hp : 0 < 96*L*Y := by positivity
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      ((by linarith : 2 ≤ 96*L).trans (le_mul_of_one_le_right (by positivity) hY))
  · rw [← div_eq_mul_inv,div_lt_one hp]
    nlinarith
  · exact le_trans (le_of_eq (show _ = Q by rw [← hQ]; field_simp; ring)) h

end SarnakK.PrimeTransfer
