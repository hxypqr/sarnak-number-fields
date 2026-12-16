module

public import SarnakK.HeckeBridgeVertical

/-!
# Central Fourier projections and finite trajectory averages
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Vertical
open MeasureTheory AddCircle
open scoped Classical BigOperators ComplexConjugate

local notation "𝕋" => AddCircle (1:ℝ)

variable {V X : Type} [Fintype V]

structure CircleShift (X : Type) where
  act : 𝕋 → X → X
  zero : ∀ x, act 0 x = x
  add : ∀ z t x, act (z+t) x = act z (act t x)

theorem fourier_arg_add (k : ℤ) (z t : 𝕋) :
    fourier k (z+t) = fourier k z * fourier k t := by
  rw [fourier_apply,fourier_apply,fourier_apply,smul_add,toCircle_add,Circle.coe_mul]

theorem coeff_shift (f : 𝕋 → ℝ) (k : ℤ) (t : 𝕋) :
    coeff (fun z => f (z+t)) k = fourier k t * coeff f k := by
  simp only [coeff,fourierCoeff,smul_eq_mul]
  rw [← integral_add_right_eq_self (μ := @haarAddCircle 1 inferInstance)
    (fun z => fourier (-k) z * (f z:ℂ)) t,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [fourier_arg_add,← mul_assoc,mul_comm (fourier k t),mul_assoc (fourier (-k) z),
    ← fourier_add,neg_add_cancel,fourier_zero,mul_one]

theorem expect_continuous {f : V → 𝕋 → ℝ} (hf : ∀ v, Continuous (f v)) :
    Continuous (fun z => 𝔼 v, f v z) := by
  simp only [Fintype.expect_eq_sum_div_card]
  exact (continuous_finsetSum _ (fun v _ => hf v)).div_const _

theorem mean_expect {f : V → 𝕋 → ℝ} (hf : ∀ v, Continuous (f v)) :
    mean (fun z => 𝔼 v, f v z) = 𝔼 v, mean (f v) := by
  simp only [mean,Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ (fun v _ => integrable_circle (hf v))]

theorem coeff_expect {f : V → 𝕋 → ℝ} (hf : ∀ v, Continuous (f v)) (k : ℤ) :
    coeff (fun z => 𝔼 v, f v z) k = 𝔼 v, coeff (f v) k := by
  simp only [coeff,fourierCoeff,Fintype.expect_eq_sum_div_card,smul_eq_mul,
    Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast,← mul_div_assoc,Finset.mul_sum]
  rw [integral_div]
  congr 1
  apply integral_finsetSum
  exact fun v _ => integrable_circle
    ((fourier (-k)).continuous.mul (Complex.continuous_ofReal.comp (hf v)))

namespace CircleShift

variable (s : CircleShift X)

def average (F : X → ℝ) (x : X) := mean (fun z => F (s.act z x))

def project (k : ℤ) (F : X → ℝ) (x : X) := coeff (fun z => F (s.act z x)) k

theorem invariant (F : X → ℝ) (t : 𝕋) (x : X) :
    s.average F (s.act t x) = s.average F x := by
  unfold average mean
  simp only [← s.add]
  exact integral_add_right_eq_self (μ := @haarAddCircle 1 inferInstance) (fun z => F (s.act z x)) t

theorem character (k : ℤ) (F : X → ℝ) (t : 𝕋) (x : X) :
    s.project k F (s.act t x) = fourier k t * s.project k F x := by
  simp only [project,← s.add]
  exact coeff_shift (fun z => F (s.act z x)) k t

theorem choose_translate {f : V → X → ℝ} (x : V → X)
    (hf : ∀ v, Continuous (fun z => f v (s.act z (x v)))) :
    ∃ z : 𝕋, (𝔼 v, s.average (f v) (x v)) ≤ (𝔼 v, f v (s.act z (x v))) := by
  unfold average
  rw [← mean_expect hf]
  exact exists_integral_le (integrable_circle (expect_continuous hf))

theorem detect {f : V → X → ℝ} (x : V → X) {L ε : ℝ}
    (hf : ∀ v, Continuous (fun z => f v (s.act z (x v))))
    (hl : ∀ v z, f v (x v) - f v (s.act z (x v)) ≤ L*‖fourier 1 z-1‖)
    (hL : 0 ≤ L) (hε : 0 < ε)
    (h : (𝔼 v, s.average (f v) (x v)) + 3*ε < (𝔼 v, f v (x v))) :
    ∃ k : ℤ, k ≠ 0 ∧ |k| < (cutoff L ε:ℤ) ∧
      ε/(cutoff L ε:ℝ) < ‖𝔼 v, s.project k (f v) (x v)‖ := by
  let g (v : V) (z : 𝕋) := f v (s.act z (x v))
  have hg (z : 𝕋) : (𝔼 v, g v 0) - (𝔼 v, g v z) ≤ L*‖fourier 1 z-1‖ := by
    rw [← Finset.expect_sub_distrib]
    cases isEmpty_or_nonempty V with
    | inl h => simp only [Finset.univ_eq_empty,Finset.expect_empty]; positivity
    | inr h =>
      apply Finset.expect_le Finset.univ_nonempty
      exact fun v _ => by simpa only [g,s.zero] using hl v z
  have hb : mean (fun z => 𝔼 v, g v z) + 3*ε < (𝔼 v, g v 0) := by
    rw [mean_expect hf]
    simpa only [g,s.zero,average] using h
  obtain ⟨k,hk,hk',h₁⟩ := frequency (expect_continuous hf) hg hε hb
  exact ⟨k,hk,hk',by rwa [coeff_expect hf] at h₁⟩

end CircleShift
end SarnakK.Vertical
