module

public import SarnakK.PlaneKSandersIterate

/-!
# Uniform control of the Fourier expansion on the Chang neighbourhood
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

variable {S : Finset (AddChar G ℂ)} {ρ : ℝ}

theorem multiplier_bound [Nonempty T]
    (hc : ∀ χ, 1/2 ≤ ‖moment T χ‖ → Controlled S ρ n χ)
    (hr : (n:ℝ)*ρ ≤ (8*2^k:ℝ)⁻¹)
    {x : G} (hx : x ∈ bohr S ρ) (χ : AddChar G ℂ) :
    ‖moment T (-χ)‖^(k+4) * ‖χ (-x)-1‖ ≤ (8*2^k:ℝ)⁻¹ := by
  rw [moment_neg,Complex.norm_conj]
  rcases le_total (1/2) ‖moment T χ‖ with h|h
  · refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (moment_bound χ))).trans ?_
    exact (hc χ h _ (bohr_neg hx)).trans hr
  have h' : ‖χ (-x)-1‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [χ.norm_apply,norm_one]; norm_num)
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h _) h' (norm_nonneg _)
    (by positivity)).trans ?_
  rw [one_div,inv_pow,pow_add]
  field_simp
  norm_num

theorem iterate_control [Nonempty T] {f : G → ℝ}
    (hc : ∀ χ, 1/2 ≤ ‖moment T χ‖ → Controlled S ρ n χ)
    (hr : (n:ℝ)*ρ ≤ (8*2^k:ℝ)⁻¹)
    (hf : (∑ χ : AddChar G ℂ, ‖freq f χ‖) ≤ 2^k)
    {x : G} (hx : x ∈ bohr S ρ) :
    |iterateSmooth T f (k+4) x - iterateSmooth T f (k+4) 0| ≤ 1/8 := by
  refine (iterate_delta T f (k+4) x (multiplier_bound hc hr hx)).trans ?_
  refine (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ (8*2^k:ℝ)⁻¹)).trans ?_
  field_simp
  norm_num

theorem small_displacement [Nonempty T] {f : G → ℝ} (hk : 1 ≤ k)
    (hu : ∀ u ∈ T, ∀ x, |f (x+u) - f x| ≤ 1/(128*(k:ℝ)))
    (hc : ∀ χ, 1/2 ≤ ‖moment T χ‖ → Controlled S ρ n χ)
    (hr : (n:ℝ)*ρ ≤ (8*2^k:ℝ)⁻¹)
    (hf : (∑ χ : AddChar G ℂ, ‖freq f χ‖) ≤ 2^k)
    {x : G} (hx : x ∈ bohr S ρ) : |f x - f 0| < 1 := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have he (z : G) : |iterateSmooth T f (k+4) z - f z| ≤ 1/8 := by
    refine (iterate_error hu _ _).trans ?_
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    push_cast
    linarith
  have h₀ := abs_le.mp (he 0)
  have h₁ := abs_le.mp (he x)
  have h₂ := abs_le.mp (iterate_control hc hr hf hx)
  rw [abs_lt]
  constructor <;> linarith

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
