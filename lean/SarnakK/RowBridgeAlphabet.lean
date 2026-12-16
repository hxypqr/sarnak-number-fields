module

public import SarnakK.RowBridgeRegime

/-!
# The size of a public record at the final concentration scale
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {M H J V Y Z m B c u : ℝ} (r : RowRegime M H J V Y Z m B c u)

include r

theorem RowRegime.record {D L : ℝ} (hd : D * L ≤ M) :
    u + D * (L * (Z / H^12)) ≤ m * ((M*H)⁻¹)^2 := by
  have hh := r.H_pos
  have hm := r.M_pos
  have hz := r.Z_pos
  have ht := r.m_pos
  have hH := r.one.trans r.maximal
  have hv : u ≤ m/H^4 := by
    rw [le_div_iff₀ (by positivity : 0 < H^4)]
    exact le_of_mul_le_mul_right (r.last.trans (r.dense.trans_eq (mul_comm _ _))) hm
  have he : D * (L * (Z / H^12)) ≤ m/H^4 := by
    have hn := (r.enough.trans (le_self_pow₀ hH (by norm_num : (8:ℕ) ≠ 0)))
    have h : M^2 ≤ H^8 := by linarith [sq_nonneg M]
    calc
      _ = (D*L)*Z / H^12 := by ring
      _ ≤ M*(M*m)/H^12 := div_le_div_of_nonneg_right
        (mul_le_mul hd r.dense hz.le hm.le) (by positivity)
      _ = M^2 * m / H^12 := by ring
      _ ≤ H^8 * m / H^12 := by gcongr
      _ = _ := by field_simp
  refine (add_le_add hv he).trans ?_
  have h := r.enough.trans (le_self_pow₀ hH (by norm_num : (2:ℕ) ≠ 0))
  rw [inv_pow,← div_eq_mul_inv,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = m * H^2 * (2*M^2) := by ring
    _ ≤ m * H^2 * H^2 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

theorem RowRegime.exponential_tail : M⁻¹ * Real.log m ≤ H / 2 := by
  have h : 8 ≤ H := r.slow.trans r.maximal
  exact ((mul_le_mul_of_nonneg_left r.log (inv_nonneg.mpr r.M_pos.le)).trans_eq
    (inv_mul_cancel₀ r.M_pos.ne')).trans (by linarith only [h])

theorem RowRegime.temperature : (M * H)⁻¹ ≤ 1 / 2 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) (((by norm_num : (2:ℝ) ≤ 8).trans r.slow).trans
    (le_mul_of_one_le_right r.M_pos.le (r.one.trans r.maximal)))

theorem RowRegime.price : H * (M * H)⁻¹ ≤ M⁻¹ := by
  have h := r.H_pos
  have hm := r.M_pos
  field_simp
  exact le_rfl

end SarnakK.RecordFit
