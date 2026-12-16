module

public import SarnakK.PlaneKSize

/-!
# Coefficient control after rounding the constant

The lifted scalar model controls only the positive-degree coefficients.
Evaluation at the centre controls the missing one, even if the initial
polynomial has no height bound.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.ArchPeriod
open NumberField NumberField.mixedEmbedding Hecke Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K
local notation "J" => Fin (Module.finrank ℚ K)


open SimLift MvPolynomial OrdinaryLaw

theorem centre_time_size (e : Coordinates K) {X L : ℝ} (hx : 0 < X)
    (h : ‖(arch_time_coordinates e).choose‖*L ≤ X)
    {z : 𝓞 K} (hz : z ∈ annulus K L X) : ‖rawTime e z‖ ≤ X^2 := by
  have hh := mixedBand_size ((mixedBand_iff_annulus hx).mpr hz)
  rw [_root_.norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx),inv_mul_le_iff₀ hx] at hh
  rw [← (arch_time_coordinates e).choose_spec z]
  refine ((arch_time_coordinates e).choose.le_opNorm _).trans ?_
  refine (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans ?_
  rw [mul_comm X L,← mul_assoc,sq]
  exact mul_le_mul_of_nonneg_right h hx.le

theorem residual_coeff {ι : Type} [Fintype ι] {X : ℝ} {m s k j l : ℕ} {c q : ℝ}
    {P : MvPolynomial ι ℝ} {x : ι → ℝ} (hx : 2 ≤ X) (hcount : termCount ι s ≤ X)
    (hx' : ‖x‖ ≤ X^2) (hq : 0 ≤ q) (hq' : q ≤ X^m)
    (hp : P.totalDegree ≤ s) (hc : ∀ a, a ≠ 0 → |P.coeff a| ≤ X^k)
    (he : |eval x (C q*P-C c)| ≤ X^j)
    (hl : j+m+k+2*s+2 ≤ l) :
    ∀ a, |(C q*P-C c).coeff a| ≤ X^l := by
  have h₁ : 1 ≤ X := by linarith
  have h₀ : 0 < X := by linarith
  intro a
  by_cases ha : a = 0
  · subst a
    let n := j+m+k+2*s+1
    have hdp := (totalDegree_sub_C_le P (P.coeff 0)).trans hp
    have h₂ (a) : |(P-C (P.coeff 0)).coeff a| ≤ X^k := by
      by_cases h : a = 0
      · simpa only [h,coeff_sub,coeff_zero_C,sub_self,abs_zero] using
          (show 0 ≤ X^k by positivity)
      rw [coeff_sub,coeff_C_of_ne_zero h,sub_zero]
      exact hc _ h
    have hh := coefficient_bound hdp (by positivity : 0 ≤ X^k) (one_le_pow₀ h₁) h₂ hx'
    have hv : |q*eval x (P-C (P.coeff 0))| ≤ X^n := by
      rw [abs_mul,abs_of_nonneg hq]
      calc
        _ ≤ X^m * (X*X^k*(X^2)^s) := by
          refine mul_le_mul hq' (hh.trans ?_) (abs_nonneg _) (by positivity)
          gcongr
        _ = X^(m+k+2*s+1) := by rw [pow_succ X (m+k+2*s),pow_add X (m+k),pow_add X m,pow_mul]; ring
        _ ≤ _ := pow_le_pow_right₀ h₁ (by unfold n; omega)
    have hid : (C q*P-C c).coeff 0 = eval x (C q*P-C c) - q*eval x (P-C (P.coeff 0)) := by
      rw [coeff_sub,coeff_C_mul,coeff_zero_C,map_sub,map_mul,eval_C,eval_C,map_sub,eval_C]
      ring
    rw [hid]
    refine (abs_sub _ _).trans ((add_le_add
      (he.trans (pow_le_pow_right₀ h₁ (by unfold n; omega : j ≤ n))) hv).trans ?_)
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ X^n)).trans
      ((pow_succ' X n).symm.le.trans (pow_le_pow_right₀ h₁ (by unfold n; omega)))
  rw [coeff_sub,coeff_C_of_ne_zero ha,sub_zero,coeff_C_mul,abs_mul,abs_of_nonneg hq]
  refine (mul_le_mul hq' (hc _ ha) (abs_nonneg _) (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ h₁ (by omega)

end SarnakK.PrimeTransfer.ArchPeriod
