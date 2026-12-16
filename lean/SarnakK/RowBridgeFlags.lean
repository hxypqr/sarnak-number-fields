module

public import SarnakK.RowBridgeCollision

/-!
# A quantitative comparison with independent flags at the sites
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V Z : Type} {M : ℝ}
variable [Fintype V] [Fintype Z] [Nonempty Z]

theorem flag_marginal (i : V) (f : Z → ℝ) :
    (𝔼 z : V → Z, f (z i)) = 𝔼 a, f a := by
  rw [← expect_resample (Z := fun _ : V => Z) (fun z => f (z i)) i]
  simp only [Function.update_self,Fintype.expect_const]

theorem flag_pair {i j : V} (hij : i ≠ j) (f : Z → Z → ℝ) :
    (𝔼 z : V → Z, f (z i) (z j)) = 𝔼 a, 𝔼 b, f a b := by
  have h := expect_resample (Z := fun _ : V => Z) (fun z => f (z i) (z j)) i
  simp only [Function.update_self,Function.update_of_ne hij.symm] at h
  rw [← h, Finset.expect_comm]
  exact Finset.expect_congr rfl fun a _ => flag_marginal j (f a)

theorem firstApprox_mean (r : V → Z) (f : Finset V → ℝ) :
    (𝔼 a : Z, firstApprox f (hitSet r (fun _ => a))) =
      𝔼 z : V → Z, firstApprox f (hitSet r z) := by
  simp only [firstApprox,hitSet,Finset.sum_filter,Finset.expect_add_distrib,
    Fintype.expect_const,Finset.expect_sum_comm]
  exact congrArg (f ∅ + ·) (Finset.sum_congr rfl fun i _ =>
    (flag_marginal i (fun a => if a = r i then f {i} - f ∅ else 0)).symm)

theorem hitSet_moment (r : V → Z) :
    (𝔼 z : V → Z, ((hitSet r z).card : ℝ) * ((hitSet r z).card - (1 : ℝ))) ≤
      (Fintype.card V : ℝ) ^ 2 / (Fintype.card Z : ℝ) ^ 2 := by
  simp only [hitSet_pairs,Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _i : V, ∑ _j : V, 1 / (Fintype.card Z : ℝ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      by_cases h : i ≠ j
      · simp only [ne_eq,h,not_false_eq_true,true_and]
        rw [flag_pair h (fun a b => if a = r i ∧ b = r j then (1 : ℝ) else 0)]
        have he (a b : Z) : (if a = r i ∧ b = r j then (1 : ℝ) else 0) =
            if a = r i then (if b = r j then 1 else 0) else 0 := by
          by_cases h : a = r i <;> simp [h]
        have hi (a : Z) :
            (𝔼 b : Z, if a = r i ∧ b = r j then (1 : ℝ) else 0) =
            if a = r i then (1 : ℝ) / Fintype.card Z else 0 := by
          by_cases h' : a = r i
          · simp only [he,ite_eq_left h',Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq']
          · simp [h']
        simp only [hi,Fintype.expect_eq_sum_div_card,Fintype.sum_ite_eq',div_div,
          sq,le_refl]
      · have he : i = j := not_ne_iff.mp h
        simp only [he,ne_eq,not_true_eq_false,false_and,ite_false,Fintype.expect_const]
        positivity
    _ = _ := by
      rw [Finset.sum_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul]
      ring

theorem flag_comparison {r : V → Z} (hr : Function.Injective r)
    (f : Finset V → ℝ) (hM : 0 ≤ M) (hf : ∀ S, |f S| ≤ M) :
    |(𝔼 a : Z, f (hitSet r (fun _ => a))) - 𝔼 z : V → Z, f (hitSet r z)| ≤
      4 * M * ((Fintype.card V : ℝ) ^ 2 / (Fintype.card Z : ℝ) ^ 2) := by
  have he (a : Z) := firstApprox_exact f (hitSet_single hr a)
  simp_rw [← he,firstApprox_mean]
  rw [abs_sub_comm,← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect fun z _ =>
    firstApprox_error f hM hf (hitSet r z)).trans ?_)
  rw [← Finset.mul_expect]
  exact mul_le_mul_of_nonneg_left (hitSet_moment r) (by positivity)

end SarnakK.RecordFit
