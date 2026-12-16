module

public import SarnakK.RaisingBridgeRescale

/-!
# Extrapolation of a real polynomial from one concentric cube to another
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open MvPolynomial
open scoped Classical

variable {ι : Type} [Fintype ι] {s : ℕ}

theorem eval_power_bound (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ s) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 1 ≤ t → ∀ x : ι → ℝ, ‖x‖ ≤ t →
      |eval x p| ≤ A*t^s := by
  let a (m : ι →₀ ℕ) := |p.coeff m|
  refine ⟨∑ m ∈ p.support, a m,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro t ht x hx
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  conv_lhs => rw [p.as_sum,map_sum]
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [eval_monomial,abs_mul,Finsupp.prod,Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc
    _ ≤ ∏ i ∈ m.support, t ^ m i := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x i).trans hx) _
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ ht ((le_totalDegree hm).trans hp)

theorem polynomial_enlarge (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ s →
      ∀ z : ι → ℝ, ∀ H B : ℝ, 0 < H → 0 ≤ B →
      (∀ x ∈ Metric.closedBall z H, |eval x p| ≤ B) →
      ∀ t : ℝ, 1 ≤ t → ∀ x ∈ Metric.closedBall z (t*H), |eval x p| ≤ A*B*t^s := by
  obtain ⟨Ω,hΩ,v,q,hv,hd,hq⟩ := unit_interpolation_degree ι s
  choose a ha h using fun j => eval_power_bound (q j) (hd j)
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun j _ => ha j)
  refine ⟨(∑ j, a j)+1,by positivity,?_⟩
  intro p hp z H B hH hB hval t ht x hx
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have he := hq (rescale z H p) ((rescale_degree z H p).trans hp)
  rw [← rescale_inverse (z := z) p x hH,he,map_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, a j * B * t^s := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [map_mul,eval_C,abs_mul,mul_comm (a j),mul_assoc]
      exact mul_le_mul (rescale_bound hH hval _ (hv j))
        (h j t ht _ (rescale_norm hH hx)) (abs_nonneg _) hB
    _ ≤ _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end SarnakK.Horizontal
