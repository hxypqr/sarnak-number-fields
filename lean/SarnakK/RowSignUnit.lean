module

public import SarnakK.RowSignRealPull
public import SarnakK.RowSignBlocks

/-!
# Supremum and coefficient norms on a fixed-degree polynomial space
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {σ : Type} [Fintype σ] {d : ℕ}

omit [Fintype σ] in
private theorem fixed_bound (P : MvPolynomial σ ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m, |P.coeff m| ≤ A := by
  refine ⟨∑ m ∈ P.support, |P.coeff m|,Finset.sum_nonneg (fun _ _ => abs_nonneg _),?_⟩
  intro m
  by_cases hm : m ∈ P.support
  · exact Finset.single_le_sum (f := fun u => |P.coeff u|) (fun _ _ => abs_nonneg _) hm
  rw [notMem_support_iff.mp hm,abs_zero]
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem unit_bound (σ : Type) [Fintype σ] (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ P : MvPolynomial σ ℝ, P.totalDegree ≤ d →
      ∀ B : ℝ, 0 ≤ B → (∀ t : σ → ℝ, ‖t‖ ≤ 1 → |eval t P| ≤ B) →
      ∀ j : Fin d, ‖blocks d P j‖ ≤ A * B := by
  obtain ⟨Ω,hΩ,v,q,hv,hq⟩ := Horizontal.unit_interpolation σ d
  choose a ha hb using fun j => fixed_bound (q j)
  have hn := Finset.sum_nonneg (s := Finset.univ) (fun j _ => ha j)
  refine ⟨(∑ j, a j)+1,by positivity,?_⟩
  intro P hp B hB h j
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  rw [blocks,block,Real.norm_eq_abs,hq P hp,coeff_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, a i * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [coeff_C_mul,abs_mul,mul_comm (a i)]
      exact mul_le_mul (h _ (hv i)) (hb i _) (abs_nonneg _) hB
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB

def termCount (σ : Type) [Fintype σ] (d : ℕ) : ℝ :=
  1 + ∑ j : Fin d, (Fintype.card (Powers σ (j.val+1)):ℝ)

theorem termCount_pos (σ : Type) [Fintype σ] (d : ℕ) : 0 < termCount σ d := by
  unfold termCount
  positivity

theorem coefficient_bound {P : MvPolynomial σ ℝ} (hp : P.totalDegree ≤ d) {B R : ℝ}
    (hb : 0 ≤ B) (hr : 1 ≤ R) (h : ∀ m, |P.coeff m| ≤ B)
    {x : σ → ℝ} (hx : ‖x‖ ≤ R) : |eval x P| ≤ termCount σ d * B * R^d := by
  have hu (j : Fin d) : |eval x (assemble (blocks d P j))| ≤
      (Fintype.card (Powers σ (j.val+1)):ℝ) * B * R^d := by
    rw [assemble,map_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i : Powers σ (j.val+1), (B * R^d) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [eval_monomial,abs_mul,Finsupp.prod,Finset.abs_prod]
        refine mul_le_mul (h _) ?_ (by positivity) hb
        calc
          _ ≤ ∏ l ∈ i.val.support, R^(i.val l) := by
            refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun l _ => ?_
            rw [abs_pow,← Real.norm_eq_abs]
            exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm x l).trans hx) _
          _ ≤ _ := by
            rw [Finset.prod_pow_eq_pow_sum]
            apply pow_le_pow_right₀ hr
            change i.val.degree ≤ d
            rw [i.property]
            exact j.isLt
      _ = _ := by simp [mul_assoc]
  conv_lhs => rw [← combine_blocks hp,map_add,eval_C,combine,map_sum]
  refine (abs_add_le _ _).trans (add_le_add
    (h 0) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hu j)) |>.trans ?_)
  rw [← Finset.sum_mul,← Finset.sum_mul,termCount,add_mul,one_mul,add_mul]
  exact add_le_add_left (le_mul_of_one_le_right hb (one_le_pow₀ hr)) _

end SarnakK.SimLift
