module

public import SarnakK.PlaneKSandersFourier

/-!
# Repeated smoothing by approximate translations
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

def iterateSmooth (T : Finset G) (f : G → ℝ) : ℕ → G → ℝ
  | 0 => f
  | n+1 => smooth T (iterateSmooth T f n)

theorem iterate_freq (T : Finset G) (f : G → ℝ) (n : ℕ) (χ : AddChar G ℂ) :
    freq (iterateSmooth T f n) χ = freq f χ * moment T (-χ)^n := by
  induction n with
  | zero => rw [iterateSmooth,pow_zero,mul_one]
  | succ n ih => rw [iterateSmooth,freq_smooth,ih,pow_succ,mul_assoc]

omit [Fintype G] in
theorem iterate_error [Nonempty T] {f : G → ℝ}
    (hf : ∀ u ∈ T, ∀ x, |f (x+u) - f x| ≤ r) (n : ℕ) (x : G) :
    |iterateSmooth T f n x - f x| ≤ n*r := by
  induction n generalizing x with
  | zero => simp [iterateSmooth]
  | succ n ih =>
    have h (u : T) : |iterateSmooth T f n (x+u.val)-f x| ≤ (n:ℝ)*r + r :=
      (abs_sub_le _ (f (x+u.val)) _).trans (add_le_add (ih _) (hf _ u.property x))
    rw [iterateSmooth,smooth,Nat.cast_succ,add_mul,one_mul,abs_le]
    constructor
    · rw [le_sub_iff_add_le]
      exact Finset.le_expect Finset.univ_nonempty fun u _ =>
        le_sub_iff_add_le.mp (abs_le.mp (h u)).1
    rw [sub_le_iff_le_add]
    exact Finset.expect_le Finset.univ_nonempty fun u _ =>
      sub_le_iff_le_add.mp (abs_le.mp (h u)).2

theorem fourier_delta (f : G → ℝ) (x : G) :
    ((f x:ℂ) - (f 0:ℂ)) = ∑ χ : AddChar G ℂ, freq f χ * (χ (-x)-1) := by
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,freq,fourier_shift,neg_neg,sum_coefficient]

theorem iterate_delta (T : Finset G) (f : G → ℝ) (n : ℕ) (x : G)
    (h : ∀ χ : AddChar G ℂ, ‖moment T (-χ)‖^n * ‖χ (-x)-1‖ ≤ r) :
    |iterateSmooth T f n x - iterateSmooth T f n 0| ≤
      (∑ χ : AddChar G ℂ, ‖freq f χ‖) * r := by
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,fourier_delta,Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
  rw [iterate_freq,norm_mul,norm_mul,norm_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h χ) (norm_nonneg _)

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
