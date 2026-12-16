module

public import SarnakK.DetectKVinogradov

/-! # A finite van der Corput estimate for complex numbers -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Weyl
open NumberField Malcev Lifting.Transport Lifting.Transport.Recurrence
open scoped Classical BigOperators

open scoped ComplexConjugate

variable {Z H : Type} [Fintype Z] [Fintype H]

theorem triangle (f : Z → ℂ) : ‖𝔼 z, f z‖ ≤ 𝔼 z, ‖f z‖ := by
  rw [Fintype.expect_eq_sum_div_card,norm_div,Complex.norm_natCast,Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

theorem star_expect (f : Z → ℂ) : conj (𝔼 z, f z) = 𝔼 z, conj (f z) := by
  simp only [Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]

theorem second [Nonempty Z] (f : Z → ℂ) :
    ‖𝔼 z, f z‖^2 ≤ ‖𝔼 z, f z * conj (f z)‖ := by
  have hc := Finset.expect_mul_sq_le_sq_mul_sq Finset.univ
    (fun z => ‖f z‖) (fun _ => (1:ℝ))
  simp only [mul_one,one_pow,Fintype.expect_const] at hc
  calc
    ‖𝔼 z, f z‖^2 ≤ (𝔼 z, ‖f z‖)^2 := by gcongr; exact triangle f
    _ ≤ 𝔼 z, ‖f z‖^2 := hc
    _ ≤ ‖𝔼 z, f z * conj (f z)‖ := by
      simp only [Fintype.expect_eq_sum_div_card,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        ← Complex.ofReal_sum,← Complex.ofReal_natCast,← Complex.ofReal_div,Complex.norm_real,
        Real.norm_eq_abs]
      exact le_abs_self _

theorem vdc [Nonempty Z] (f : H → Z → ℂ) :
    ‖𝔼 h, 𝔼 z, f h z‖^2 ≤ 𝔼 h, 𝔼 k, ‖𝔼 z, f h z * conj (f k z)‖ := by
  have he (g : H → ℂ) : (𝔼 h, g h) * conj (𝔼 h, g h) =
      𝔼 h, 𝔼 k, g h * conj (g k) := by
    rw [star_expect, Finset.expect_mul]
    simp only [Finset.mul_expect]
  rw [Finset.expect_comm]
  refine (second (fun z => 𝔼 h, f h z)).trans ?_
  simp only [he]
  rw [Finset.expect_comm]
  refine (triangle _).trans (Finset.expect_le_expect fun h _ => ?_)
  rw [Finset.expect_comm]
  exact triangle _

end SarnakK.PrimeTransfer.MarkWave.Weyl
