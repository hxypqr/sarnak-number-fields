module

public import SarnakK.MarkWaveMonomial
public import SarnakK.MarkWaveAllowed

/-!
# An explicit Lipschitz bound from rational coefficient heights

The number of variables is not assumed fixed. Every exponent is
bounded by the total degree, giving a uniform bound on the support.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open MvPolynomial Hecke
open scoped Classical BigOperators

variable {r s D : ℕ} {R : ℝ}

def polyCost (r s D : ℕ) := (s+1)^r * (D+1) * (s+1)

theorem polyCost_pos (r s D : ℕ) : 0 < polyCost r s D := by unfold polyCost; positivity

theorem polyCost_tower {r s D : ℕ → ℕ} (hr : TowerBound r) (hs : TowerBound s)
    (hD : TowerBound D) : TowerBound (fun n => polyCost (r n) (s n) (D n)) := by
  have h := hs.add (TowerBound.const 1)
  exact ((variable_power h hr).mul (hD.add (TowerBound.const 1))).mul h

variable {I : Type} [Fintype I] {p : MvPolynomial I ℚ} {x y : I → ℝ}

theorem coefficient_total (hp : PolySize s D p) (hr : Fintype.card I ≤ r) :
    (p.support.card:ℝ)*D*(s+1:ℝ) ≤ (polyCost r s D:ℝ) := by
  have hh := (polynomial_card hp.degree).trans (Nat.pow_le_pow_right (by omega) hr)
  unfold polyCost
  exact_mod_cast Nat.mul_le_mul_right (s+1) (Nat.mul_le_mul hh (Nat.le_succ D))

theorem polynomial_size (hp : PolySize s D p) (hr : Fintype.card I ≤ r)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) :
    ‖p.eval₂ (algebraMap ℚ ℝ) x‖ ≤ polyCost r s D * R^s := by
  have hr' := zero_le_one.trans hR
  rw [eval₂_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (D:ℝ)*R^s) ?_).trans ?_)
  · intro a ha
    rw [norm_mul]
    have h := (PairBound.monomial hR hx hx a).raise hR (norm_nonneg _)
      ((le_totalDegree ha).trans hp.degree)
    exact mul_le_mul (rational_size (hp.num a)) h.left (norm_nonneg _) (Nat.cast_nonneg _)
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (by positivity)
    (le_add_of_nonneg_left (Nat.cast_nonneg s))).trans (coefficient_total hp hr)) (by positivity)

theorem polynomial_lip (hp : PolySize s D p) (hr : Fintype.card I ≤ r)
    (hR : 1 ≤ R) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖p.eval₂ (algebraMap ℚ ℝ) x-p.eval₂ (algebraMap ℚ ℝ) y‖ ≤
      polyCost r s D * R^s * ‖x-y‖ := by
  have hr' := zero_le_one.trans hR
  rw [eval₂_eq,eval₂_eq,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (g := fun _ => (D:ℝ)*((s:ℝ)*R^s*‖x-y‖)) ?_).trans ?_)
  · intro a ha
    rw [← mul_sub,norm_mul]
    have h := (PairBound.monomial hR hx hy a).raise hR (norm_nonneg _)
      ((le_totalDegree ha).trans hp.degree)
    exact mul_le_mul (rational_size (hp.num a)) h.diff (norm_nonneg _) (Nat.cast_nonneg _)
  rw [Finset.sum_const,nsmul_eq_mul]
  simp only [← mul_assoc]
  have hc : (p.support.card:ℝ)*D*s ≤ (polyCost r s D:ℝ) :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans
      (coefficient_total hp hr)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (norm_nonneg _)

end SarnakK.PrimeTransfer.MarkWave
