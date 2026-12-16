module

public import SarnakK.PlaneKSandersCroot
public import SarnakK.PlaneKSandersChang

/-!
# Fourier cost of one averaging step
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

def indic (A : Finset G) (x : G) : ℝ := if x ∈ A then 1 else 0

omit [AddCommGroup G] [Fintype G] in
theorem indic_range (A : Finset G) (x : G) : indic A x ∈ Set.Icc (0:ℝ) 1 := by
  unfold indic
  split <;> simp

omit [Fintype G] in
theorem smooth_range [Nonempty A] {f : G → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1)
    (x : G) : smooth A f x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨Finset.expect_nonneg fun _ _ => (hf _).1,Finset.expect_le Finset.univ_nonempty
    fun _ _ => (hf _).2⟩

theorem freq_smooth (A : Finset G) (f : G → ℝ) (χ : AddChar G ℂ) :
    freq (smooth A f) χ = freq f χ * moment A (-χ) := by
  unfold freq coefficient smooth moment
  simp only [← mean_cast,Finset.expect_mul,Finset.mul_expect]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun a _ => ?_
  refine Fintype.expect_equiv (Equiv.addRight a.val) _ _ fun x => ?_
  change (f (x+a.val):ℂ)*χ x = (f (x+a.val):ℂ)*χ (x+a.val)*(-χ) a.val
  rw [mul_assoc,AddChar.neg_apply,← AddChar.map_add_eq_mul,add_neg_cancel_right]

theorem moment_neg (A : Finset G) (χ : AddChar G ℂ) :
    moment A (-χ) = conj (moment A χ) := by
  simp only [moment,Fintype.expect_eq_sum_div_card,AddChar.neg_apply,
    AddChar.map_neg_eq_conj,map_div₀,map_sum,map_natCast]

theorem moment_scale (A : Finset G) (χ : AddChar G ℂ) :
    (A.card:ℂ)*moment A χ = Fintype.card G * freq (indic A) χ := by
  rw [moment,← Fintype.card_coe,freq,coefficient,Fintype.card_mul_expect,
    Fintype.card_mul_expect]
  simp only [indic,apply_ite Complex.ofReal,Complex.ofReal_one,Complex.ofReal_zero,ite_mul,
    one_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  exact Finset.sum_attach A χ

theorem moment_le [Nonempty A] (hA : (Fintype.card G:ℝ) ≤ 2^k * A.card)
    (χ : AddChar G ℂ) : ‖moment A (-χ)‖ ≤ 2^k * ‖freq (indic A) χ‖ := by
  have h := congrArg norm (moment_scale A χ)
  rw [norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_natCast] at h
  have ha : 0 < (A.card:ℝ) := by rw [← Fintype.card_coe]; positivity
  rw [moment_neg,Complex.norm_conj]
  apply le_of_mul_le_mul_left _ ha
  rw [h,← mul_assoc,mul_comm (A.card:ℝ)]
  exact mul_le_mul_of_nonneg_right hA (norm_nonneg _)

theorem freq_square {f : G → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑ χ : AddChar G ℂ, ‖freq f χ‖^2) ≤ 1 := by
  rw [freq,parseval]
  refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (hf x).1]
  exact pow_le_one₀ (hf x).1 (hf x).2

theorem smooth_cost [Nonempty A] (hA : (Fintype.card G:ℝ) ≤ 2^k * A.card)
    {f : G → ℝ} (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    (∑ χ : AddChar G ℂ, ‖freq (smooth A f) χ‖) ≤ 2^k := by
  have hh (χ : AddChar G ℂ) :
      ‖freq (smooth A f) χ‖ ≤ 2^k * ((‖freq f χ‖^2 + ‖freq (indic A) χ‖^2)/2) := by
    rw [freq_smooth,norm_mul]
    refine (mul_le_mul_of_nonneg_left (moment_le hA χ) (norm_nonneg _)).trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith [sq_nonneg (‖freq f χ‖ - ‖freq (indic A) χ‖)]
  refine (Finset.sum_le_sum (s := Finset.univ) fun χ _ => hh χ).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib]
  exact mul_le_of_le_one_right (by positivity) (by linarith [freq_square hf,freq_square (indic_range A)])

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
