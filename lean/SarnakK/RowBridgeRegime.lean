module

public import SarnakK.RowBridgeConstants

/-!
# A common scale for the two concentration arguments
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

/-- J and V count the sites in the lower and upper windows, H is an
upper bound for J over all prefixes and m counts the top prime ideals.
The lower cap is B and the two log dictionary budgets are c and u.
The single slow scale M absorbs constants, geometric losses and the
cost Z/m of sampling one prime. -/
structure RowRegime (M H J V Y Z m B c u : ℝ) : Prop where
  slow : 8 ≤ M
  cap : 0 ≤ B
  size : J ≤ H
  first : max 1 B * max 1 c * M^6 ≤ J
  last : u * H^4 * M ≤ Z
  order : Y ≤ Z
  separation : H^3 ≤ Y
  lower : Z * J ≤ M * V
  upper : V ≤ M * Y * J
  dense : Z ≤ M * m
  log : Real.log m ≤ M

variable {M H J V Y Z m B c u : ℝ} (r : RowRegime M H J V Y Z m B c u)

include r

theorem RowRegime.one : 1 ≤ M := (by norm_num : (1 : ℝ) ≤ 8).trans r.slow

theorem RowRegime.power : M^6 ≤ J := by
  exact (le_mul_of_one_le_left (by positivity : 0 ≤ M^6)
    (one_le_mul_of_one_le_of_one_le (le_max_left 1 B) (le_max_left 1 c))).trans r.first

theorem RowRegime.maximal : M ≤ H :=
  ((le_self_pow₀ r.one (by norm_num : (6 : ℕ) ≠ 0)).trans r.power).trans r.size

theorem RowRegime.band : M ≤ m := by
  have hM := r.one
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < M)
  calc
    _ = M^2 := (sq _).symm
    _ ≤ H^3 := (pow_le_pow_right₀ hM (by norm_num : 2 ≤ 3)).trans
      (pow_le_pow_left₀ (by positivity) r.maximal _)
    _ ≤ _ := r.separation.trans (r.order.trans r.dense)

theorem RowRegime.top : m⁻¹ * Z ≤ M^2 := by
  have hm := (zero_lt_one.trans_le r.one).trans_le r.band
  rw [inv_mul_le_iff₀ hm,mul_comm m]
  exact r.dense.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ r.one (by norm_num)) hm.le)

theorem RowRegime.gap {X d : ℝ} (hx : 0 ≤ X) (hX : X ≤ M * V) (hd : d ≤ M) :
    d * X < Y * H^3 := by
  have hM := r.one
  have hH := r.maximal
  have hH₁ := hM.trans hH
  have hJ := r.power
  have hY := r.separation
  have hY' : 0 < Y := (by positivity : 0 < H^3).trans_le hY
  have hm : M^3 < H := (pow_lt_pow_right₀ ((by norm_num : (1:ℝ)<8).trans_le r.slow)
    (by norm_num : 3 < 6)).trans_le (hJ.trans r.size)
  calc
    _ ≤ M * (M * (M * Y * H)) := by
      refine (mul_le_mul hd hX hx (by positivity)).trans ?_
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (r.upper.trans (mul_le_mul_of_nonneg_left r.size (by positivity))) (by positivity))
        (by positivity)
    _ = M^3 * (Y * H) := by ring
    _ < H^2 * (Y * H) := mul_lt_mul_of_pos_right
      (hm.trans_le (le_self_pow₀ (hM.trans hH) (by norm_num))) (by positivity)
    _ = _ := by ring

theorem RowRegime.weight : B * M^6 ≤ J :=
  (mul_le_mul_of_nonneg_right
    ((le_max_right 1 B).trans (le_mul_of_one_le_right
      (zero_le_one.trans (le_max_left 1 B)) (le_max_left 1 c))) (by positivity : 0 ≤ M^6)).trans
    r.first

theorem RowRegime.weight_power {k : ℕ} (hk : k ≤ 6) : B * M^k ≤ J :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ r.one hk) r.cap).trans r.weight

theorem RowRegime.budget : B * c * M^6 ≤ J := by
  have hm := (zero_le_one.trans (le_max_left 1 c))
  exact (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (le_max_right 1 c) r.cap).trans
      (mul_le_mul_of_nonneg_right (le_max_right 1 B) hm))
    (by positivity : 0 ≤ M^6)).trans r.first
theorem RowRegime.six : 4 * M^4 ≤ M^6 := by
  have h := r.slow
  have h₄ : 4 ≤ M^2 := by nlinarith
  calc
    _ ≤ M^2 * M^4 := by gcongr
    _ = _ := by ring

theorem RowRegime.huge : 4 * M^4 ≤ H := r.six.trans (r.power.trans r.size)

theorem RowRegime.enough : 2 * M^2 ≤ H := by
  have hM := r.one
  exact (mul_le_mul (by norm_num : (2 : ℝ) ≤ 4)
    (pow_le_pow_right₀ hM (by norm_num : (2 : ℕ) ≤ 4))
    (by positivity) (by norm_num)).trans r.huge

theorem RowRegime.J_pos : 0 < J := (one_le_pow₀ r.one (n := 6)).trans r.power |>
  zero_lt_one.trans_le

theorem RowRegime.H_pos : 0 < H := r.J_pos.trans_le r.size

theorem RowRegime.Z_pos : 0 < Z :=
  (pow_pos r.H_pos _).trans_le (r.separation.trans r.order)

theorem RowRegime.V_pos : 0 < V :=
  pos_of_mul_pos_right ((mul_pos r.Z_pos r.J_pos).trans_le r.lower)
    (zero_le_one.trans r.one)

theorem RowRegime.M_pos : 0 < M := zero_lt_one.trans_le r.one

theorem RowRegime.m_pos : 0 < m := r.M_pos.trans_le r.band

end SarnakK.RecordFit
