module

public import SarnakK.CharBridgeBroad

/-! # A uniform polynomial disk bound supplies every low-frequency twist -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter

theorem quiet_direction {σ : ↥(normOne K) →ₜ* Circle} {t P : ℝ}
    (hP : 8 ≤ P) (h : NearChar (polarChar σ t) (8/P) (1/4)) :
    NearChar (polarChar σ 0) (2/P) 1 := by
  intro x hx
  have hP' : 0 < P := by linarith
  have hx' : ‖x.val-1‖ ≤ 1/2 := hx.le.trans ((div_le_iff₀ hP').mpr (by linarith))
  let y := direction x.val
  have hy : ‖y.val.val-1‖ < 8/P := (direction_distance hx').trans_lt
    ((mul_lt_mul_of_pos_left hx (by norm_num : (0:ℝ) < 4)).trans_eq (by ring))
  have he := h y.val hy
  change ‖((σ (direction y.val.val) *
    Circle.exp (Real.log (mixedEmbedding.norm y.val.val) * t) : Circle) : ℂ) - 1‖ ≤ 1/4 at he
  change ‖((σ y * Circle.exp (Real.log (mixedEmbedding.norm x.val) * 0) : Circle) : ℂ) - 1‖ ≤ 1
  have hn : mixedEmbedding.norm y.val.val = 1 := y.property
  rw [direction_normOne,hn,Real.log_one,zero_mul,Circle.exp_zero,mul_one] at he
  rw [mul_zero,Circle.exp_zero,mul_one]
  exact he.trans (by norm_num)

theorem BroadGrowth.low (h : BroadGrowth K) : LowConductor K := by
  obtain ⟨C,hC,hp⟩ := h
  refine ⟨C,hC,?_⟩
  intro N hN
  refine ⟨3,by norm_num,?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1024*N))] with X hX
  intro i h₈ hlog d hd hd' σ t hnear τ hτ χ D hχ
  have hP : 0 < (2:ℝ)^i := by positivity
  have hX' := hP.trans_le hlog
  have hN' := zero_lt_one.trans_le hN
  have hd₁ : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hd₂ : (d:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast hd'
  have hδ : 2/(2:ℝ)^i ≤ 1 := (div_le_one hP).mpr (by linarith)
  refine ⟨2*d,1024*N*(2/(2:ℝ)^i)⁻¹,by linarith,?_,?_,?_⟩
  · exact one_le_mul_of_one_le_of_one_le (by linarith) ((one_le_inv₀ (by positivity)).mpr hδ)
  · rw [inv_div,show 2*(d:ℝ)*(1024*N*(2^i/2)) = 1024*N*d*2^i by ring,
      show Real.log X^3 = Real.log X * Real.log X * Real.log X by ring]
    exact mul_le_mul (mul_le_mul hX (hd₂.trans hlog) (by positivity)
      (hP.le.trans hlog)) hlog hP.le (by positivity)
  intro ν ψ
  apply hp.polar hd hN (by positivity) hδ hτ (quiet_direction h₈ hnear) (D ν ψ)
  have he (φ : V → ℂ) : normMode 0 φ = φ := by
    ext x
    simp [normMode,normOsc]
  rw [he]
  exact hχ ν ψ

end SarnakK.Hecke