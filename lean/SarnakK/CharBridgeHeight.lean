module

public import SarnakK.CharBridgeExponential

/-! # From local control on mixed units to the analytic conductor bound -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open NormedSpace

variable (K) in
theorem arch_height :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ φ : V → ℂ, Angular φ → ∀ H : ℝ, 1 ≤ H →
      (∀ x : Vˣ, ‖x.val-1‖ < H⁻¹ → ‖φ x.val-1‖ ≤ 3/2) → ArchHeight φ (M*H) := by
  obtain ⟨δ,hδ,hδ',hball⟩ := exponential_ball K
  have hM : 1 ≤ 8 / δ := (one_le_div hδ).mpr (by linarith)
  refine ⟨8 / δ,hM,?_⟩
  intro φ ha H hH hx z hz
  obtain ⟨t,ht⟩ := ha.exponential z
  refine ⟨t,?_,ht⟩
  by_contra! h
  have hH' := zero_lt_one.trans_le hH
  have hp : 0 < |t| := lt_trans (by positivity) h
  have hne := abs_pos.mp hp
  let r := Real.pi/t
  have hr : |r| < δ / (2*H) := by
    unfold r
    rw [abs_div,abs_of_pos Real.pi_pos]
    rw [div_mul_eq_mul_div] at h
    have h₀ := (div_lt_iff₀ hδ).mp h
    rw [div_lt_div_iff₀ hp (by positivity)]
    nlinarith [Real.pi_lt_four]
  have hn : ‖r • z‖ < δ / (2*H) := by
    rw [_root_.norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt hr
  have hn' : ‖r • z‖ < δ := hn.trans_le (div_le_self hδ.le (by linarith))
  have hu : ‖exp (r • z) - 1‖ < H⁻¹ := by
    refine (hball _ hn').trans_lt ((mul_lt_mul_of_pos_left hn (by norm_num : (0:ℝ) < 2)).trans_le ?_)
    field_simp
    linarith
  have he := hx (isUnit_exp (r • z)).unit hu
  change ‖φ (exp (r • z))-1‖ ≤ 3/2 at he
  rw [ht,show r*t = Real.pi by unfold r; field_simp,Circle.coe_exp,Complex.exp_pi_mul_I,
    show (-1:ℂ)-1 = -2 by norm_num,norm_neg] at he
  norm_num at he

end SarnakK.Hecke