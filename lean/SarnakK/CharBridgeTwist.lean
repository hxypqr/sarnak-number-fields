module

public import SarnakK.CharBridgeRadial
public import SarnakK.MellinSup

/-! # Polynomial radial cost of a norm modulation -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex Set
open scoped ContDiff

variable {f : ℝ → ℂ} {r R : ℝ}

theorem twistNorm_iterate (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (t : ℝ) (k : ℕ) {x M : ℝ}
    (hx : 0 < x) (hm : ∀ j ≤ k, ‖radial^[j] f x‖ ≤ M) :
    ‖radial^[k] (twistNorm t f) x‖ ≤ (1 + |t|)^k * M := by
  induction k generalizing f M with
  | zero =>
    simpa only [Function.iterate_zero_apply,twistNorm,norm_mul,normOsc_unit t hx,
      one_mul,pow_zero] using (show ‖normOsc t x‖ * ‖f x‖ ≤ ‖f x‖ from by
        rw [normOsc_unit t hx,one_mul]).trans (hm 0 le_rfl)
  | succ k ih =>
    rw [Function.iterate_succ_apply,radial_twistNorm hr hf hs,pow_succ,mul_assoc]
    apply ih (shiftRadial_smooth hf t) (shiftRadial_support hs t)
    intro j hj
    rw [radial_shiftRadial hf,shiftRadial]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      add_mul,one_mul,add_comm M]
    have hh := hm (j+1) (by omega)
    rw [Function.iterate_succ_apply'] at hh
    exact add_le_add (mul_le_mul_of_nonneg_left (hm j (by omega)) (abs_nonneg _)) hh

def highRadialFactor (r R : ℝ) (N : ℕ) : ℝ :=
  3^(N+2) * max 1 ((r ^ (sigma₀ - 1) + R) * max (R-r) 0)

theorem highRadialFactor_pos (r R : ℝ) (N : ℕ) : 0 < highRadialFactor r R N := by
  unfold highRadialFactor
  positivity

theorem highMellinCost_twist (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x, f x ≠ 0 → x ∈ Icc r R) (t : ℝ) (N : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hm : ∀ j ≤ N+2, ∀ x : ℝ, 0 < x → ‖radial^[j] f x‖ ≤ M) :
    highMellinCost N (twistNorm t f) ≤ highRadialFactor r R N * (1 + |t|)^(N+2) * M := by
  have hsup := (mellin_iterate hr (twistNorm_smooth hr hf hs t)
    (twistNorm_support hs t) (N+2)).2.1
  have hb := stripMass_sup hr hsup (fun x hx =>
    twistNorm_iterate hr hf hs t (N+2) hx (fun j hj => hm j hj x hx))
  rw [highMellinCost,highRadialFactor,mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))) (by positivity)

end SarnakK.Hecke
