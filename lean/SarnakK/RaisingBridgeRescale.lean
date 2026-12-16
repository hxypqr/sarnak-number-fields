module

public import SarnakK.RaisingBridgeInterpolation

/-!
# Affine rescaling of a multivariate polynomial

The total degree bound is independent of the centre. Interpolation on a
box gives a Lipschitz constant with the inverse radius as its only scale loss.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open MvPolynomial
open scoped Classical

variable {ι κ : Type} {s : ℕ}

theorem substitution_degree {R : Type} [CommSemiring R] (f : ι → MvPolynomial κ R)
    (hf : ∀ i, (f i).totalDegree ≤ s) (p : MvPolynomial ι R) :
    (bind₁ f p).totalDegree ≤ p.totalDegree * s := by
  conv_lhs => rw [p.as_sum,map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  simp only [monomial_eq,map_mul,bind₁_C_right,Finsupp.prod,map_prod,map_pow,bind₁_X_right]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ m.support, m i * s := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ _ := by rw [← Finset.sum_mul]; exact Nat.mul_le_mul_right s (le_totalDegree hm)

theorem substitution_eval {R : Type} [CommSemiring R] (f : ι → MvPolynomial κ R)
    (p : MvPolynomial ι R) (x : κ → R) :
    eval x (bind₁ f p) = eval (fun i => eval x (f i)) p := by
  simpa only [aeval_eq_eval] using aeval_bind₁ x f p

def rescale (z : ι → ℝ) (H : ℝ) : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  bind₁ fun i => C (z i) + C H * X i

theorem rescale_degree (z : ι → ℝ) (H : ℝ) (p : MvPolynomial ι ℝ) :
    (rescale z H p).totalDegree ≤ p.totalDegree := by
  have hd (i : ι) : (C (z i) + C H * X i).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ?_ ((totalDegree_mul _ _).trans ?_))
    · simp
    simp
  simpa only [rescale,Nat.mul_one] using substitution_degree _ hd p

theorem rescale_eval (z : ι → ℝ) (H : ℝ) (p : MvPolynomial ι ℝ) (x : ι → ℝ) :
    eval x (rescale z H p) = eval (z + H • x) p := by
  simp only [rescale,substitution_eval,map_add,map_mul,eval_C,eval_X,Pi.add_def,Pi.smul_def,
    smul_eq_mul]

variable [Fintype ι] {H B : ℝ} {z : ι → ℝ} {p : MvPolynomial ι ℝ}

theorem rescale_bound (hH : 0 < H)
    (h : ∀ x ∈ Metric.closedBall z H, |eval x p| ≤ B) :
    ∀ x : ι → ℝ, ‖x‖ ≤ 1 → |eval x (rescale z H p)| ≤ B := by
  intro x hx
  rw [rescale_eval]
  apply h
  rw [Metric.mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
    abs_of_pos hH]
  simpa using mul_le_mul_of_nonneg_left hx hH.le

theorem rescale_norm {x : ι → ℝ} {t : ℝ} (hH : 0 < H)
    (hx : x ∈ Metric.closedBall z (t*H)) : ‖H⁻¹ • (x-z)‖ ≤ t := by
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hH),inv_mul_le_iff₀ hH,mul_comm H]
  exact hx

omit [Fintype ι] in
theorem rescale_inverse (p : MvPolynomial ι ℝ) (x : ι → ℝ) (hH : 0 < H) :
    eval (H⁻¹ • (x-z)) (rescale z H p) = eval x p := by
  rw [rescale_eval,smul_inv_smul₀ hH.ne',add_sub_cancel]

theorem polynomial_lip (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ s →
      ∀ z : ι → ℝ, ∀ H B : ℝ, 0 < H → 0 ≤ B →
      (∀ x ∈ Metric.closedBall z H, |eval x p| ≤ B) →
      ∀ x ∈ Metric.closedBall z H, ∀ y ∈ Metric.closedBall z H,
      |eval x p - eval y p| ≤ A * B / H * ‖x-y‖ := by
  obtain ⟨A,hA,h⟩ := unit_polynomial_lip ι s
  refine ⟨A,hA,?_⟩
  intro p hp z H B hH hB hval x hx y hy
  have hs (u) (hu : u ∈ Metric.closedBall z H) : ‖H⁻¹ • (u-z)‖ ≤ 1 :=
    rescale_norm hH (by simpa)
  have ht := h _ ((rescale_degree z H p).trans hp) B hB (rescale_bound hH hval)
    _ _ (hs x hx) (hs y hy)
  rw [rescale_inverse _ _ hH,rescale_inverse _ _ hH,← smul_sub,sub_sub_sub_cancel_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hH),← mul_assoc,← div_eq_mul_inv] at ht
  exact ht

end SarnakK.Horizontal
