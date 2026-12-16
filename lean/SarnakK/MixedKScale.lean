module

public import SarnakK.MixedKHessian
public import SarnakK.PhaseKRoom

/-!
# Polynomial sizes for the Dirichlet denominator and the horizontal obstruction
-/

@[expose] public section
noncomputable section
namespace SarnakK.MixedCentral
open scoped BigOperators Classical

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def denominator (U r : ℕ) := U^8 * (U^12)^r

def threshold (U r : ℕ) := denominator U r * U^12

def precision (U r : ℕ) : ℝ := (↑(denominator U r)*(U:ℝ)^10)⁻¹

variable {U r j k : ℕ} {M S X T d a : ℝ}

theorem denominator_bound (hx : (U:ℝ) ≤ X) :
    (denominator U r:ℝ) ≤ X^(8+12*r) := by
  unfold denominator
  push_cast
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_left₀ (by positivity) hx _

theorem threshold_bound (hu : 128 ≤ (U:ℝ)) :
    (U:ℝ) ≤ threshold U r := by
  have h : 1 ≤ (U:ℝ) := by linarith
  unfold threshold denominator
  push_cast
  rw [← pow_mul,← pow_add,← pow_add]
  exact le_self_pow₀ h (by omega)

theorem scalar_precision (hu : 128 ≤ (U:ℝ)) (hm : M ≤ U) (hs : S ≤ U) :
    2*M + S ≤ precision U r * threshold U r := by
  have h₀ : 0 < (U:ℝ) := by linarith
  have hu' := Nat.cast_pos.mp h₀
  have hp : 0 < (denominator U r:ℝ) := by unfold denominator; positivity
  rw [precision,threshold,Nat.cast_mul,Nat.cast_pow]
  have he : (↑(denominator U r)*(U:ℝ)^10)⁻¹ * ((denominator U r:ℝ)*(U:ℝ)^12) = (U:ℝ)^2 := by
    field_simp
  rw [he]
  nlinarith

theorem precision_loss (hu : 128 ≤ (U:ℝ)) (hr : (r:ℝ) ≤ U) (hm : M ≤ U) :
    loss (Fin r) (denominator U r) (U^12) M (precision U r) ≤ ((U:ℝ)^8)⁻¹ := by
  have h₀ : 0 < (U:ℝ) := by linarith
  have hu' := Nat.cast_pos.mp h₀
  have hp : 0 < (denominator U r:ℝ) := by unfold denominator; positivity
  rw [loss,Fintype.card_fin,Nat.cast_pow,precision]
  calc
    _ ≤ (denominator U r:ℝ)*(↑(denominator U r)*(U:ℝ)^10)⁻¹ +
        (U:ℝ)*(1/(U:ℝ)^12*U) := by
      apply add_le_add le_rfl
      apply le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hm (by positivity)) (Nat.cast_nonneg r))
      gcongr
    _ = 2/(U:ℝ)^10 := by field_simp; ring
    _ ≤ _ := by
      rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      rw [show (U:ℝ)^10 = (U:ℝ)^2*U^8 by ring]
      exact mul_le_mul_of_nonneg_right (by nlinarith : (2:ℝ) ≤ (U:ℝ)^2) (by positivity)
        |>.trans_eq (one_mul _).symm

theorem phase_size (hu : 128 ≤ (U:ℝ)) (hx : (U:ℝ) ≤ X) (hr : (r:ℝ) ≤ U)
    (hm : 0 ≤ M) (hm' : M ≤ X^k) :
    upper (Fin r) (denominator U r) M ≤ X^(8+12*r+k+3) := by
  have h : 1 ≤ X := by linarith
  have hx₀ : 0 < X := by linarith
  have hn := denominator_bound (r:=r) hx
  have h₁ : 1 ≤ X^(8+12*r) := one_le_pow₀ h
  have h₂ : (denominator U r:ℝ)+1 ≤ X^(8+12*r)*X := by
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : (2:ℝ) ≤ X) (by positivity : 0 ≤ X^(8+12*r))]
  rw [upper,Fintype.card_fin]
  calc
    _ ≤ X^(8+12*r) + X*(X^(8+12*r)*X)*X^k := by gcongr; exact hr.trans hx
    _ ≤ X^(8+12*r) * X^2 * X^k + X*(X^(8+12*r)*X)*X^k := by
      exact add_le_add ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ h)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h))) le_rfl
    _ = 2*X^(8+12*r+k+2) := by rw [pow_add X (8+12*r+k) 2,pow_add X (8+12*r) k]; ring
    _ ≤ _ := by
      rw [show 8+12*r+k+3 = 8+12*r+k+2+1 by omega,pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem phase_accuracy (hu : 128 ≤ (U:ℝ)) (ht : 0 < T) (ht' : T ≤ X)
    (hx : (U:ℝ) ≤ X) (hr : (r:ℝ) ≤ U) (hd : d ≤ U)
    (ha : 0 ≤ a) (ha' : a ≤ U) (hm : 0 ≤ M) (hm' : M ≤ X^k)
    (hj : 8+12*r+k+12 ≤ j) :
    d*((U:ℝ)^6*(2*Real.pi*T*upper (Fin r) (denominator U r) M + a)*
      (2*(X^j)⁻¹)) ≤ 1/4 := by
  let n := 8+12*r+k+3
  have h : 1 ≤ X := by linarith
  have h₀ : 0 < X := by linarith
  have hc := phase_size hu hx hr hm hm'
  have hp : 2*Real.pi ≤ 8 := by linarith [Real.pi_lt_four]
  have hh : a ≤ X*X^n := (ha'.trans hx).trans
    (le_mul_of_one_le_right h₀.le (one_le_pow₀ h))
  have hg : (X^j)⁻¹ ≤ (X^(n+9))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ h (by unfold n; omega))
  have hu' : 0 ≤ upper (Fin r) (denominator U r) M := by unfold upper; positivity
  calc
    _ ≤ X*(X^6*(8*X*X^n+X*X^n)*(2*(X^(n+9))⁻¹)) := by
      apply le_trans (mul_le_mul_of_nonneg_right (hd.trans hx) (by positivity))
      gcongr
    _ = 18/X := by rw [pow_add]; field_simp; ring
    _ ≤ _ := by rw [div_le_iff₀ h₀]; linarith

end SarnakK.MixedCentral
