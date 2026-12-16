module

public import SarnakK.RaisingBridgeRescale

/-!
# Highest coefficients on translated cubes

Affine rescaling preserves the top term up to the expected power of the
radius. This makes the highest-degree coefficient bound independent of
the centre of the cube.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open MvPolynomial
open scoped Classical

variable {ι : Type} {s : ℕ}

private theorem rescale_monomial (z : ι → ℝ) (H : ℝ) (m : ι →₀ ℕ) (a : ℝ) :
    let p := monomial m a
    rescale z H p = C (H^p.totalDegree) * p ∨
    (rescale z H p - C (H^p.totalDegree) * p).totalDegree < p.totalDegree := by
  refine induction_on_monomial (motive := fun p : MvPolynomial ι ℝ =>
    rescale z H p = C (H^p.totalDegree) * p ∨
    (rescale z H p - C (H^p.totalDegree) * p).totalDegree < p.totalDegree) ?_ ?_ m a
  · intro b
    left
    simp [rescale]
  intro p i ih
  by_cases hp : p = 0
  · left; simp [hp]
  right
  rw [totalDegree_mul_of_isDomain hp (X_ne_zero _),totalDegree_X]
  have he : rescale z H (p * X i) - C (H^(p.totalDegree+1)) * (p*X i) =
      C (z i) * rescale z H p +
      C H * (rescale z H p - C (H^p.totalDegree) * p) * X i := by
    have hX : rescale z H (X i) = C (z i) + C H * X i := bind₁_X_right _ _
    rw [map_mul,hX,pow_succ,map_mul]
    ring
  rw [he]
  refine Nat.lt_succ_of_le ((totalDegree_add _ _).trans (max_le ?_ ?_))
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact rescale_degree _ _ _
  rcases ih with h|h
  · rw [h,sub_self,mul_zero,zero_mul,totalDegree_zero]; exact Nat.zero_le _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  refine Nat.succ_le_of_lt ((totalDegree_mul _ _).trans_lt ?_)
  rw [totalDegree_C,zero_add]
  exact h

theorem rescale_top_coeff (p : MvPolynomial ι ℝ) (hp : p.totalDegree ≤ s)
    (z : ι → ℝ) (H : ℝ) (m : ι →₀ ℕ) (hm : (m.sum fun _ n => n) = s) :
    (rescale z H p).coeff m = H^s * p.coeff m := by
  have hm' : (∑ i ∈ m.support, m i) = s := hm
  conv_lhs => rw [p.as_sum,map_sum,coeff_sum]
  conv_rhs => rw [p.as_sum,coeff_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  let q := monomial u (p.coeff u)
  have hq : q.totalDegree ≤ s :=
    (totalDegree_monomial_le _ _).trans ((le_totalDegree hu).trans hp)
  change (rescale z H q).coeff m = H^s * q.coeff m
  rcases lt_or_eq_of_le hq with hlt|heq
  · have hlt' := hlt.trans_eq hm'.symm
    rw [coeff_eq_zero_of_totalDegree_lt ((rescale_degree z H q).trans_lt hlt'),
      coeff_eq_zero_of_totalDegree_lt hlt',mul_zero]
  rw [← coeff_C_mul,← sub_eq_zero,← coeff_sub,← heq]
  rcases rescale_monomial z H u (p.coeff u) with h|h
  · change rescale z H q = C (H^q.totalDegree)*q at h
    rw [h,sub_self]; simp
  exact coeff_eq_zero_of_totalDegree_lt (h.trans_eq (heq.trans hm'.symm))

private theorem coeff_bound (p : MvPolynomial ι ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m, |p.coeff m| ≤ A := by
  refine ⟨∑ m ∈ p.support, |p.coeff m|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro m
  by_cases hm : m ∈ p.support
  · exact Finset.single_le_sum (f := fun u => |p.coeff u|) (fun _ _ => abs_nonneg _) hm
  rw [notMem_support_iff.mp hm,abs_zero]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem polynomial_top_bound (ι : Type) [Fintype ι] (s : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ p : MvPolynomial ι ℝ, p.totalDegree ≤ s →
      ∀ z : ι → ℝ, ∀ H B : ℝ, 0 < H → 0 ≤ B →
      (∀ x ∈ Metric.closedBall z H, |eval x p| ≤ B) →
      ∀ m : ι →₀ ℕ, (m.sum fun _ n => n) = s → |p.coeff m| * H^s ≤ A*B := by
  obtain ⟨Ω,hΩ,v,q,hv,hq⟩ := unit_interpolation ι s
  choose a ha h using fun j => coeff_bound (q j)
  have hh := Finset.sum_nonneg (s := Finset.univ) (fun j _ => ha j)
  refine ⟨(∑ j, a j)+1,by positivity,?_⟩
  intro p hp z H B hH hB hval m hm
  have he := hq (rescale z H p) ((rescale_degree z H p).trans hp)
  have ha' : |p.coeff m| * H^s = |(rescale z H p).coeff m| := by
    rw [rescale_top_coeff p hp z H m hm,abs_mul,abs_pow,abs_of_pos hH,mul_comm]
  rw [ha',he,coeff_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j, a j * B := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [coeff_C_mul,abs_mul,mul_comm (a j)]
      exact mul_le_mul (rescale_bound hH hval _ (hv j)) (h j m) (abs_nonneg _) hB
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      gcongr
      exact le_add_of_nonneg_right zero_le_one

end SarnakK.Horizontal
