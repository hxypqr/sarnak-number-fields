module

public import Mathlib

/-!
# From a logarithmically normalized power saving to a positive lower bound

The estimate may be given on any parameter space. No monotonicity of
the scales is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Filter Topology

variable {α : Type*} {l : Filter α} {X : α → ℝ} {F : α → ℂ} {m : ℂ}

theorem normalized_prime_limit (hx : Tendsto X l atTop) {c δ : ℝ} (hd : 0 < δ)
    (h : ∀ᶠ i in l, Real.log (X i) / X i * ‖F i - (X i : ℂ) * m‖ ≤ c * (X i) ^ (-δ)) :
    Tendsto (fun i => F i / (X i : ℂ)) l (𝓝 m) := by
  have hz : Tendsto (fun i => c * (X i) ^ (-δ)) l (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using ((tendsto_rpow_neg_atTop hd).comp hx).const_mul c
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h, hx.eventually (eventually_gt_atTop 0),
    (Real.tendsto_log_atTop.comp hx).eventually (eventually_ge_atTop 1),
    (tendsto_order.mp hz).2 ε hε] with i hi hp hl he
  have hn : (X i : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have ha : F i / (X i : ℂ) - m = (F i - (X i : ℂ) * m) / (X i : ℂ) := by
    field_simp
  rw [dist_eq_norm,ha,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine lt_of_le_of_lt (le_trans ?_ hi) he
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) hl) hp.le

theorem prime_mass_lower (hx : Tendsto X l atTop)
    (hf : Tendsto (fun i => F i / (X i : ℂ)) l (𝓝 m)) (hm : m ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in l, c * X i ≤ ‖F i‖ := by
  have hp := norm_pos_iff.mpr hm
  refine ⟨‖m‖ / 2, half_pos hp,?_⟩
  filter_upwards [hx.eventually (eventually_gt_atTop 0),
    (tendsto_order.mp hf.norm).1 _ (half_lt_self hp)] with i hx' hi
  change ‖m‖ / 2 < ‖F i / (X i : ℂ)‖ at hi
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx'] at hi
  exact ((lt_div_iff₀ hx').mp hi).le

end SarnakK.Hecke
