module

public import SarnakK.RowBridgeRegime

/-!
# Lower-dictionary and marked-row budgets under a common slow scale
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {M H J V Y Z m B c u : ℝ} (r : RowRegime M H J V Y Z m B c u)

include r

theorem RowRegime.charge : B * Z / V * M^2 * (2 * c) ≤ M⁻¹^2 := by
  have hv := r.V_pos
  have hb := r.cap
  have hm := r.M_pos
  have hz := r.Z_pos
  have ht : 2 * (B*c) * M^5 ≤ J := by
    by_cases hc : 0 ≤ c
    · calc
        _ = (B*c*M^5)*2 := by ring
        _ ≤ (B*c*M^5)*M := by gcongr; linarith [r.slow]
        _ = B*c*M^6 := by ring
        _ ≤ _ := r.budget
    · have h : B*c ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge hc)
      exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by norm_num) h) (by positivity)).trans r.J_pos.le
  have he := (mul_le_mul_of_nonneg_left ht hz.le).trans r.lower
  field_simp
  apply le_of_mul_le_mul_left _ hm
  linarith only [he]

theorem RowRegime.first_term {N : ℝ} (hN : 2*N ≤ Z) :
    B * (2*N) / V ≤ M := by
  rw [div_le_iff₀ r.V_pos]
  have hb : B ≤ J := by simpa using r.weight_power (k := 0) (by norm_num)
  exact ((mul_le_mul_of_nonneg_left hN r.cap).trans
    (mul_le_mul_of_nonneg_right hb r.Z_pos.le)).trans
      ((mul_comm J Z).trans_le r.lower)

theorem RowRegime.envelope {X N d : ℝ} (hx : 0 ≤ X) (hX : X ≤ M*V) (hd : d ≤ M)
    (hn : 0 < N) (hN : 2*N ≤ Z) :
    B * (2*N) * (1 + d*X/N) / V ≤ H := by
  have hv := r.V_pos
  have hb := r.cap
  have hm := r.M_pos
  have h₁ : 2*M ≤ J := by
    have h : 2 * M ≤ 4 * M^4 := mul_le_mul (by norm_num : (2:ℝ) ≤ 4)
      (le_self_pow₀ r.one (by norm_num)) hm.le (by norm_num)
    exact h.trans (r.six.trans r.power)
  have h₂ : 4 * B * M^2 ≤ J := by
    have h := (pow_le_pow_right₀ r.one (by norm_num : (2:ℕ) ≤ 4))
    calc
      _ = B * (4 * M^2) := by ring
      _ ≤ B * (4 * M^4) := by gcongr
      _ ≤ B * M^6 := mul_le_mul_of_nonneg_left r.six hb
      _ ≤ _ := r.weight
  have hs : d * X / V ≤ M^2 := by
    rw [div_le_iff₀ hv,sq,mul_assoc]
    exact mul_le_mul hd hX hx hm.le
  calc
    _ = B * (2*N) / V + 2*B*(d*X/V) := by field_simp
    _ ≤ M + 2*B*M^2 := add_le_add (r.first_term hN) (mul_le_mul_of_nonneg_left hs (by positivity))
    _ ≤ _ := by linarith only [h₁,h₂,r.size]

theorem RowRegime.variance {N : ℝ} (hn : 0 < N) (hN : 2*N ≤ Z) :
    B * (2*N * (2*N)) / V ≤ m * M⁻¹ := by
  have hv := r.V_pos
  have hb := r.cap
  have hm := r.M_pos
  have hz := r.Z_pos
  have h := r.m_pos
  rw [← div_eq_mul_inv,div_le_div_iff₀ hv hm]
  apply le_of_mul_le_mul_left _ hm
  calc
    _ ≤ M * (B * (Z * (M*m)) * M) := by
      have ht := hN.trans r.dense
      gcongr
    _ = Z * (B * M^3) * m := by ring
    _ ≤ Z * J * m := by
      have := r.weight_power (k := 3) (by norm_num)
      gcongr
    _ ≤ M * V * m := mul_le_mul_of_nonneg_right r.lower h.le
    _ = _ := by ring

end SarnakK.RecordFit
