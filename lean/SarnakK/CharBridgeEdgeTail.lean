module

public import SarnakK.CharBridgeEdgeScalar
public import SarnakK.EdgeMain

/-! # Uniform decay of the spectral graph error for moduli of arbitrary polynomial size -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

open Filter

set_option maxHeartbeats 1400000 in
theorem edgeError_tail {a u c B C L N : ℝ} {d : ℕ}
    (ha : 0 ≤ a) (hu : 0 ≤ u) (hc : 0 ≤ c) (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hL : 0 ≤ L) (hN : 1 ≤ N) (hd : 0 < d) (R k : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ b Q : ℕ, 0 < b → (b:ℝ) ≤ X^R →
      (Real.log X)^32 ≤ (Q:ℝ) → ∀ δ : ℝ, (X^k)⁻¹ ≤ δ → δ ≤ 1 →
      edgeError a u c B C L N d b Q δ ≤ (Q:ℝ)^(-(1:ℝ)/20) := by
  let κ := ((1+R+k:ℕ):ℝ)
  let Z := 2*c*(B*L)*((d:ℝ)*R)
  let D := highPrice a u C c (2^d) (B*L) 0 κ + Z
  have hX₀ := (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/400)).comp Real.tendsto_log_atTop
  filter_upwards [hX₀.eventually (eventually_ge_atTop D),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (2048*N)] with X hD hF hX
  intro b Q hb hb' hQ δ hδ hδ'
  have hB' := zero_lt_one.trans_le hB
  have hN' := zero_lt_one.trans_le hN
  have hXp : 0 < X := by linarith
  have hδp := (by positivity : 0 < (X^k)⁻¹).trans_le hδ
  have hQ₀ := (le_self_pow₀ hF (by norm_num : 32 ≠ 0)).trans hQ
  have hQ₁ := hF.trans hQ₀
  have hY := le_self_pow₀ hQ₁ hd.ne'
  have hD' : D ≤ (Q:ℝ)^((1:ℝ)/400) :=
    hD.trans (Real.rpow_le_rpow (zero_le_one.trans hF) hQ₀ (by norm_num))
  have h₁ : 1 ≤ 2*(b:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*b)
  have h₂ : 1 ≤ 1024*N*δ⁻¹ :=
    one_le_mul_of_one_le_of_one_le (by linarith) ((one_le_inv₀ hδp).mpr hδ')
  have hlog : Real.log ((2*(b:ℝ))*(1024*N*δ⁻¹)) ≤ κ*Real.log X := by
    unfold κ
    rw [← Real.log_pow,pow_add,pow_add,pow_one]
    refine Real.log_le_log (by positivity) ?_
    have hδ₁ : δ⁻¹ ≤ X^k := (inv_anti₀ (by positivity) hδ).trans_eq (inv_inv _)
    rw [show (2*(b:ℝ))*(1024*N*δ⁻¹) = (2048*N*b)*δ⁻¹ by ring]
    exact mul_le_mul (mul_le_mul hX hb' (by positivity) hXp.le) hδ₁ (by positivity) (by positivity)
  have hm : 2*c*(B*L)*((d:ℝ)*Real.log b) ≤ Z * Real.log X := by
    have hlogb := Real.log_le_log (by positivity) hb'
    rw [Real.log_pow] at hlogb
    unfold Z
    rw [mul_assoc (2*c*(B*L)),mul_assoc (d:ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogb (by positivity)) (by positivity)
  have hz : 0 ≤ Z := by unfold Z; positivity
  exact (div_le_div_of_nonneg_right
    (log_window_cost ha hu h₁ h₂ hC hc (by positivity : 0 < (2:ℝ)^d) (by positivity)
      hF (hQ₁.trans hY) hz hlog hm) (by positivity)).trans
    (price_absorb hQ₁ hF hY hD' hQ)

end SarnakK.PrimeTransfer.ArchPeriod