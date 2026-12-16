module

public import SarnakK.LawEntropyCosts

/-!
# The geometric growth of g pays for the information step

Only the prefix stages use the small initial rate. By the first
suffix stage the exponent dominates all the later polynomial prices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke CellLaw EntropyScale Filter Topology
open scoped Classical BigOperators

namespace EntropyScale

theorem factor_growth {j : ℕ} {t : ℝ} (ht : t ≤ (j:ℝ)/5) :
    Real.exp t ≤ (13/10:ℝ)^j := by
  have h₀ : Real.exp (1/5) ≤ 13/10 :=
    (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num)
  refine le_trans ?_ (pow_le_pow_left₀ (Real.exp_pos _).le h₀ j)
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  linarith only [ht]

theorem prefix_growth {u : ℝ} (hu : 1 ≤ u) {j : ℕ} (hj : early u ≤ j) :
    u^20 ≤ (13/10:ℝ)^j := by
  have h : 100 * Real.log u ≤ (j:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hj)
  have h₀ := zero_lt_one.trans_le hu
  calc
    _ = Real.exp (20 * Real.log u) := by
      rw [show (20:ℝ) = ((20:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log h₀]
    _ ≤ _ := factor_growth (by linarith only [h])

theorem terminal_growth (u : ℝ) : Real.exp (20*u) ≤ (13/10:ℝ)^(depth u) := by
  have h : 100 * u ≤ (depth u : ℝ) := Nat.le_ceil _
  exact factor_growth (by linarith only [h])

theorem prefix_room (a : ℝ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ u : ℝ in atTop, a + 48 * u * Real.log u ≤ α * u^2 / 10 := by
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    power_log (by positivity : 0 < 490/α) 1] with u ha hu hl h
  rw [pow_one,div_mul_eq_mul_div,div_le_iff₀ hα] at h
  linarith only [ha,mul_le_mul_of_nonneg_left h (zero_le_one.trans hu),
    le_mul_of_one_le_right (zero_le_one.trans hu) hl]

theorem slope_large {α : ℝ} (hα : 0 < α) :
    ∀ᶠ u : ℝ in atTop, u ≤ α * u^2 := by
  filter_upwards [eventually_ge_atTop (1/α),eventually_ge_atTop (0:ℝ)] with u hu h
  rw [div_le_iff₀ hα] at hu
  linarith only [mul_le_mul_of_nonneg_right hu h]

end EntropyScale

namespace EntropyGrid

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K}
local notation "dK" => Module.finrank ℚ K

theorem prices (K : Type) [Field K] [NumberField K] {α : ℝ} (hα : 0 < α) :
    ∀ᶠ u : ℝ in atTop, ∀ {A : BallSupply K} {C L : ℕ} {P : Source A} {G : Mesh K C L},
      ∀ B : Chain P G u, B.Cheap → ∀ M g : ℝ, α*u^2 ≤ g →
      ∀ j < depth u, 8 * (B.plan M g).D j * B.price j ≤
        Real.exp ((B.plan M g).g j / 10) := by
  let d := Module.finrank ℚ K
  let a := Real.log (8 * (2:ℝ)^(3*d))
  filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (1818:ℝ),
    prefix_room a hα,slope_large hα] with u ha hu hp hg
  intro A C L P G B h M g h₀ j hj
  have ht := (theta_gt d B.one).le
  have h₂ := theta_le (show 1 ≤ d from Module.finrank_pos) B.one
  have hD : (B.plan M g).D j ≤ (2:ℝ)^(3*d) :=
    pow_le_pow_left₀ (zero_le_one.trans ht) h₂ _
  have h₁ := zero_lt_one.trans_le (B.price_one j)
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hD (by norm_num : (0:ℝ) ≤ 8)) h₁.le) ?_
  rw [← Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) h₁.ne']
  change a + Real.log (B.price j) ≤ g * (13/10:ℝ)^j / 10
  have hlarge := (B.one.trans hg).trans h₀
  by_cases he : j < early u
  · refine (add_le_add le_rfl (h.prefix_price j he)).trans (hp.trans ?_)
    exact div_le_div_of_nonneg_right (h₀.trans (le_mul_of_one_le_right
      (zero_le_one.trans hlarge) (one_le_pow₀ (by norm_num)))) (by norm_num)
  · have hu' : 20 ≤ u^2 := by nlinarith
    have hpow : 20 * u^18 ≤ u^20 := by
      simpa only [← pow_add] using (mul_le_mul_of_nonneg_right hu' (show 0 ≤ u^18 by positivity))
    have hlow := (prefix_growth B.one (not_lt.mp he)).trans
      (le_mul_of_one_le_left (by positivity) hlarge)
    linarith only [hlow,hpow,h.any_price hu j hj,ha,le_self_pow₀ B.one (by decide : 18 ≠ (0:ℕ))]

end EntropyGrid
end SarnakK.OrdinaryLaw
