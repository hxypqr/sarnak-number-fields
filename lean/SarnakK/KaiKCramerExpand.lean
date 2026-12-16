module

public import Mathlib

/-!
# The remainder in truncated inclusion and exclusion

We work pointwise with factors in [0,1]. A weighted average of the
remainder is controlled by one elementary symmetric polynomial.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Cramer
open scoped Classical BigOperators

variable {ι : Type} {p : ι} {P : Finset ι}

def truncation (P : Finset ι) (k : ℕ) (f : ι → ℝ) : ℝ :=
  ∑ t ∈ P.powerset, if t.card < k then ∏ i ∈ t, -f i else 0

def stratum (P : Finset ι) (k : ℕ) (f : ι → ℝ) : ℝ :=
  ∑ t ∈ P.powerset, if t.card = k then ∏ i ∈ t, f i else 0

theorem sum_insert (hp : p ∉ P) (g : Finset ι → ℝ) :
    ∑ t ∈ (insert p P).powerset, g t =
      ∑ t ∈ P.powerset, g t + ∑ t ∈ P.powerset, g (insert p t) := by
  have hm (t) (ht : t ∈ P.powerset) : p ∉ t := fun h => hp (Finset.mem_powerset.mp ht h)
  rw [Finset.powerset_insert,Finset.sum_union,Finset.sum_image]
  · intro a ha b hb he
    have he' := congrArg (fun t : Finset ι => t.erase p) he
    simpa [hm a ha,hm b hb] using he'
  apply Finset.disjoint_left.mpr
  intro t ht hi
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hi
  exact hm _ ht (Finset.mem_insert_self _ _)

theorem truncation_insert (hp : p ∉ P) (k : ℕ) (f : ι → ℝ) :
    truncation (insert p P) (k+1) f = truncation P (k+1) f - f p * truncation P k f := by
  unfold truncation
  rw [sum_insert hp,sub_eq_add_neg,Finset.mul_sum,← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hm : p ∉ t := fun h => hp (Finset.mem_powerset.mp ht h)
  simp only [Finset.card_insert_of_notMem hm,Nat.add_lt_add_iff_right,Finset.prod_insert hm,
    mul_ite,mul_zero,neg_mul,neg_ite,neg_zero]

theorem stratum_insert (hp : p ∉ P) (k : ℕ) (f : ι → ℝ) :
    stratum (insert p P) (k+1) f = stratum P (k+1) f + f p * stratum P k f := by
  unfold stratum
  rw [sum_insert hp,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  have hm : p ∉ t := fun h => hp (Finset.mem_powerset.mp ht h)
  simp only [Finset.card_insert_of_notMem hm,Nat.add_right_cancel_iff,Finset.prod_insert hm,
    mul_ite,mul_zero]

theorem truncate (P : Finset ι) (k : ℕ) (f : ι → ℝ) (hf : ∀ i ∈ P, f i ∈ Set.Icc (0:ℝ) 1) :
    |(∏ i ∈ P, (1 - f i)) - truncation P k f| ≤ stratum P k f := by
  induction P using Finset.induction_on generalizing k with
  | empty => cases k <;> simp [truncation,stratum]
  | @insert p P hp ih =>
    cases k with
    | zero =>
      have he : stratum (insert p P) 0 f = 1 := by simp [stratum]
      rw [he,show truncation (insert p P) 0 f = 0 by simp [truncation],sub_zero]
      rw [abs_of_nonneg (Finset.prod_nonneg fun i hi => sub_nonneg.mpr (hf i hi).2)]
      exact Finset.prod_le_one₀ (fun i hi => sub_nonneg.mpr (hf i hi).2)
        (fun i hi => sub_le_self _ (hf i hi).1)
    | succ k =>
      have hf' := fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have h₀ := (hf p (Finset.mem_insert_self _ _)).1
      rw [truncation_insert hp,stratum_insert hp,Finset.prod_insert hp,
        sub_mul,one_mul,sub_sub_sub_comm,← mul_sub]
      refine (abs_sub _ _).trans (add_le_add (ih (k+1) hf') ?_)
      rw [abs_mul,abs_of_nonneg h₀]
      exact mul_le_mul_of_nonneg_left (ih k hf') h₀

theorem stratum_bound (P : Finset ι) (k : ℕ) (f : ι → ℝ) (hf : ∀ i ∈ P, 0 ≤ f i) :
    stratum P k f ≤ (2:ℝ)⁻¹^k * Real.exp (2 * ∑ i ∈ P, f i) := by
  rw [inv_pow,le_inv_mul_iff₀ (by positivity)]
  calc
    _ ≤ ∏ i ∈ P, (1 + 2 * f i) := by
      rw [Finset.prod_one_add,stratum,Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht => ?_
      rw [Finset.prod_mul_distrib,Finset.prod_const]
      by_cases he : t.card = k
      · rw [ite_eq_left he,he]
      rw [ite_eq_right he,mul_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun i hi =>
        hf i (Finset.mem_powerset.mp ht hi))
    _ ≤ _ := by
      rw [Finset.mul_sum,Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun i hi =>
        add_nonneg zero_le_one (mul_nonneg (by norm_num) (hf i hi)))
        (fun i _ => by rw [add_comm]; exact Real.add_one_le_exp _)

end SarnakK.PrimeClasses.Kai.Cramer
