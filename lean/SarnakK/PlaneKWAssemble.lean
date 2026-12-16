module

public import SarnakK.PlaneKWNear

/-!
# Recovering an entire homogeneous layer with one denominator
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph.Weyl
open NumberField OrdinaryLaw Filter Horizontal SimLift MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "dK" => Module.finrank ℚ K

variable {ι : Type} [Fintype ι] {s L A : ℕ}

theorem common_hits {u : ι → ℝ} (_ha : 1 ≤ A) (h : ∀ i, Hit L s A (u i)) :
    ∃ N : ℕ, 0 < N ∧ N ≤ A^Fintype.card ι ∧ ∃ b : ι → ℤ,
      ∀ i, |(N:ℝ)*u i - b i| * (L:ℝ)^s ≤ (A:ℝ)^(Fintype.card ι+1) := by
  choose q hq hq' n hn using h
  let N := ∏ i, q i
  have hp : 0 < N := Finset.prod_pos fun i _ => hq i
  have hu : N ≤ A^Fintype.card ι := by
    simpa using Finset.prod_le_prod (s:=Finset.univ) (f:=q) (g:=fun _ => A)
      (fun i _ => hq' i)
  have hdiv (i : ι) : q i ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose r hr using hdiv
  refine ⟨N,hp,hu,fun i => (r i:ℤ)*n i,?_⟩
  intro i
  have hr' : r i ≤ A^Fintype.card ι := by
    have h₁ := Nat.le_mul_of_pos_left (r i) (hq i)
    rw [← hr i] at h₁
    exact h₁.trans hu
  rw [hr i,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,mul_comm (q i:ℝ),mul_assoc,← mul_sub,
    abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_assoc,pow_succ]
  exact mul_le_mul (by exact_mod_cast hr') (hn i) (by positivity) (by positivity)

theorem near_assemble (ha : 1 ≤ A) (v : Powers ι s → ℝ) (hv : ∀ i, Hit L s A (v i)) :
    let n := Fintype.card (Powers ι s)
    Near s L ((n+1)*A^(n+1)) (assemble v) := by
  intro n
  obtain ⟨N,hN,hN',b,hb⟩ := common_hits ha hv
  refine ⟨N,assemble b,hN,hN'.trans ((Nat.pow_le_pow_right ha (Nat.le_succ n)).trans
    (Nat.le_mul_of_pos_left _ (by omega))), (assemble_homogeneous _).totalDegree_le,?_⟩
  intro x hx
  rw [assemble,assemble,realPoly,map_sum,map_sum,map_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Powers ι s, (A:ℝ)^(n+1) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [map_monomial,eval_monomial,eval_monomial,← mul_assoc,← sub_mul,abs_mul]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (hb i)
      rw [Finsupp.prod,Finset.abs_prod]
      calc
        _ ≤ ∏ j ∈ i.val.support, (L:ℝ)^(i.val j) := by
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
          rw [abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm x j).trans hx) _
        _ = _ := by rw [Finset.prod_pow_eq_pow_sum,show ∑ j ∈ i.val.support, i.val j = s from i.property]
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) (by positivity)

end SarnakK.PrimeTransfer.MarkGraph.Weyl
