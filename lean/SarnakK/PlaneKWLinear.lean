module

public import SarnakK.PlaneKWCorrelate

/-!
# The weighted linear Weyl estimate
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

open ArchPeriod ColourMatrix

theorem near_integer (t : ℝ) : ∃ n : ℤ, |t-n| ≤ ‖wave t-1‖ := by
  let z := Circle.exp (2*Real.pi*t)
  obtain ⟨n,hn⟩ := Circle.exp_eq_exp.mp (Circle.exp_arg z).symm
  have he : 2*Real.pi*(t-(n:ℝ)) = (wave t).arg := by
    change 2*Real.pi*t = (wave t).arg + n*(2*Real.pi) at hn
    linarith
  refine ⟨n,?_⟩
  have hπ := Real.pi_gt_three
  have hl : |(wave t).arg| ≤ 2*Real.pi*‖wave t-1‖ := by
    by_cases h : ‖wave t-1‖ ≤ 1/2
    · have h₁ := chart_log_diff h (y:=1) (by simp)
      rw [Complex.log_one,sub_zero] at h₁
      rw [← Complex.log_im]
      exact ((Complex.abs_im_le_norm _).trans h₁).trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    have h₂ : |(wave t).arg| ≤ Real.pi :=
      abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
    exact h₂.trans (by nlinarith)
  rw [← he,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at hl
  exact le_of_mul_le_mul_left hl (by positivity)

theorem linear_shift (e : Coordinates K) (i : J) (q : ℕ) {P : MvPolynomial J ℝ}
    (hp : P.totalDegree ≤ 1) (x : 𝓞 K) :
    eval (rawTime e (x+offset e i q)) P =
      (q:ℝ)*P.coeff (Finsupp.single i 1) + eval (rawTime e x) P := by
  let Q := shift i q P - shift i 0 P
  have hd : Q.totalDegree ≤ 0 := subtract_shift_degree hp i _ _
  have he := congrArg (eval (rawTime e x))
    (totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd))
  have hc : Q.coeff 0 = (q:ℝ)*P.coeff (Finsupp.single i 1) := by
    simpa only [sub_zero,zero_add,Finsupp.zero_apply,Nat.cast_zero,mul_one] using
      subtract_shift_top (s:=0) hp i q 0 0 (by simp)
  rw [hc,eval_C] at he
  simp only [Q,map_sub,shift_eval,Pi.single_zero,zero_add] at he
  rw [map_add,offset_raw,add_comm]
  refine Eq.trans ?_ (sub_eq_iff_eq_add.mp he)
  refine congrArg (fun v : J → ℝ => eval (v + rawTime e x) P) ?_
  funext j
  simp [Pi.single_apply]

theorem linear_error (e : Coordinates K) (i : J) {L D q : ℕ}
    (hl : 0 < L) (hq : q ≤ L)
    {P : MvPolynomial J ℝ} {w : 𝓞 K → ℂ} (hp : P.totalDegree ≤ 1)
    (hw : Slow e 1 L D w)
    (h : ∀ n ∈ cube e L, ‖w (n+offset e i q)-w n‖ ≤ (D:ℝ)/L*q) :
    ‖mean e L (signal e P w)‖ * ‖wave (q*P.coeff (Finsupp.single i 1))-1‖ ≤
      (D:ℝ)/L*q + 2*dK*q/(L:ℝ) := by
  let f := signal e P w
  let c := wave (q*P.coeff (Finsupp.single i 1))
  let a := offset e i q
  have h₀ : ‖mean e L f*c - mean e L (fun x => f (x+a))‖ ≤ (D:ℝ)/L*q := by
    rw [mean,mean,Finset.expect_mul,← Finset.expect_sub_distrib]
    refine (norm_avg_le _ _).trans (Finset.expect_le
      (Finset.card_pos.mp (by rw [card_cube]; positivity)) ?_)
    intro x hx
    have he : f x*c - f (x+a) = (w x-w (x+a))*wave (eval (rawTime e x) P)*c := by
      simp only [f,signal,a,c,linear_shift e i q hp,wave_add]
      ring
    rw [he,norm_mul,norm_mul,wave_norm,show ‖c‖ = 1 from wave_norm _,mul_one,mul_one,
      norm_sub_rev]
    exact h x hx
  rw [← norm_mul,mul_sub,mul_one]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₀ (mean_shift e hl hq (hw.unit P) i))

end SarnakK.PrimeTransfer.MarkGraph.Weyl
