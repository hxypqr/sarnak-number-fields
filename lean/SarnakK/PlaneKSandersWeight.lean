module

public import SarnakK.PlaneKSandersAverage

/-!
# A single Riesz factor for a large Fourier coefficient

The phase is the conjugate of the normalized coefficient, without
division. Its real projection has average at least 1/4 on the dense
set and absolute value at most one everywhere.
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

theorem mean_real (f : X → ℂ) : (𝔼 x, (f x).re) = (𝔼 x, f x).re := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,
    ← Complex.ofReal_natCast,Complex.div_ofReal_re,Complex.re_sum]

theorem mean_cast (f : X → ℝ) : (𝔼 x, (f x:ℂ)) = ((𝔼 x, f x:ℝ):ℂ) := by
  simp only [Fintype.expect_eq_sum_div_card,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast]

theorem mean_norm (f : X → ℂ) : ‖𝔼 x, f x‖ ≤ 𝔼 x, ‖f x‖ := by
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

def moment (T : Finset G) (χ : AddChar G ℂ) : ℂ := 𝔼 x : T, χ x.val

theorem moment_bound [Nonempty T] (χ : AddChar G ℂ) : ‖moment T χ‖ ≤ 1 := by
  refine (mean_norm (fun x : T => χ x.val)).trans (Finset.expect_le Finset.univ_nonempty fun x _ => ?_)
  exact (χ.norm_apply x.val).le

def wave (T : Finset G) (χ : AddChar G ℂ) (x : G) := (conj (moment T χ) * χ x).re

theorem wave_bound [Nonempty T] (χ : AddChar G ℂ) (x : G) : |wave T χ x| ≤ 1 := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,Complex.norm_conj,AddChar.norm_apply,mul_one]
  exact moment_bound _

omit [Fintype G] in
theorem wave_mean (T : Finset G) (χ : AddChar G ℂ) :
    (𝔼 x : T, wave T χ x.val) = ‖moment T χ‖^2 := by
  unfold wave
  rw [mean_real,← Finset.mul_expect]
  change (conj (moment T χ) * moment T χ).re = _
  rw [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

def reward (T : Finset G) (χ : AddChar G ℂ) (x : G) := wave T χ x / 16 - 1/128

theorem reward_exp [Nonempty T] (χ : AddChar G ℂ) (x : G) :
    exp (reward T χ x) ≤ 1 + wave T χ x/16 := by
  have h := abs_le.mp (wave_bound (T := T) χ x)
  have hs : |reward T χ x| ≤ 9/128 := by
    rw [reward,abs_le]; constructor <;> linarith
  have he := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (hs.trans (by norm_num)))
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at hsq
  unfold reward at *
  linarith

omit [Fintype G] in
theorem reward_mean [Nonempty T] {χ : AddChar G ℂ} (hχ : 1/2 ≤ ‖moment T χ‖) :
    1/128 ≤ 𝔼 x : T, reward T χ x.val := by
  unfold reward
  rw [Finset.expect_sub_distrib,Fintype.expect_const,← Finset.expect_div,wave_mean]
  nlinarith

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
