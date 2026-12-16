module

public import SarnakK.HeckeBridgeJets

/-!
# Rational coefficient extraction on a positive univariate grid
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

def gridWeight (d j i : ℕ) : ℚ :=
  (Lagrange.basis (Finset.range (d+1)) (fun n : ℕ => (↑(n+1):ℚ)) i).coeff j

def blend (d j : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ Finset.range (d+1), f (i+1) * (gridWeight d j i:ℝ)

theorem gridWeight_cast (d j i : ℕ) :
    (gridWeight d j i:ℝ) = (Lagrange.basis (Finset.range (d+1)) (node 1) i).coeff j := by
  change (algebraMap ℚ ℝ) _ = _
  rw [gridWeight,← coeff_map]
  simp only [Lagrange.basis,Polynomial.map_prod,Lagrange.basisDivisor,Polynomial.map_mul,
    Polynomial.map_C,Polynomial.map_sub,Polynomial.map_X,map_inv₀,map_sub,map_natCast,Polynomial.map_natCast,node,one_mul]

theorem blend_coeff {P : Polynomial ℝ} (hp : P.natDegree ≤ d)
    {f : ℕ → ℝ} (h : ∀ n : ℕ, f n = P.eval (n:ℝ)) (j : ℕ) :
    blend d j f = P.coeff j := by
  have hd : P.degree < ↑(Finset.range (d+1)).card := by
    rw [Finset.card_range]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  conv_rhs =>
    rw [Lagrange.eq_interpolate (node_inj Nat.one_pos).injOn hd,Lagrange.interpolate_apply,
      finsetSum_coeff]
  simp only [blend,h,gridWeight_cast,coeff_C_mul,node,one_mul]

theorem blend_moment {k : ℕ} (hk : k ≤ d) (j : ℕ) (a : ℝ) :
    blend d j (fun n => a*(n:ℝ)^k) = if k = j then a else 0 := by
  have h : (monomial k a).natDegree ≤ d := (natDegree_monomial_le _).trans hk
  rw [blend_coeff h (fun n => eval_monomial.symm) j,coeff_monomial]

theorem eval_range {P : Polynomial ℝ} (hp : P.natDegree ≤ d) (x : ℝ) :
    P.eval x = ∑ i ∈ Finset.range (d+1), P.coeff i * x^i := by
  rw [eval_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp)) ?_
  intro i _ hi
  rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < i by
    simp only [Finset.mem_range,not_lt] at hi; omega),zero_mul]

theorem blend_scale {P : Polynomial ℝ} (hp : P.natDegree ≤ d) (x : ℝ) (j : ℕ) :
    blend d j (fun n => P.eval ((n:ℝ)*x)) = P.coeff j*x^j := by
  unfold blend
  simp only [eval_range hp,mul_pow,Finset.sum_mul]
  rw [Finset.sum_comm]
  have he (k) (hk : k ∈ Finset.range (d+1)) :
      ∑ i ∈ Finset.range (d+1), P.coeff k * (↑(i+1:ℕ)^k * x^k) * (gridWeight d j i:ℝ) =
        if k = j then P.coeff k*x^k else 0 := by
    rw [← blend_moment (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Finset.sum_congr rfl he]
  by_cases hj : j ≤ d
  · simp [Finset.mem_range,Nat.lt_succ_of_le hj]
  have h : P.natDegree < j := hp.trans_lt (lt_of_not_ge hj)
  simp [hj,coeff_eq_zero_of_natDegree_lt h]

def blendNorm (d : ℕ) : ℕ :=
  ⌈∑ j ∈ Finset.range (d+1), ∑ i ∈ Finset.range (d+1), |(gridWeight d j i:ℝ)|⌉₊

def blendDen (d : ℕ) : ℕ :=
  ∏ j ∈ Finset.range (d+1), ∏ i ∈ Finset.range (d+1), (gridWeight d j i).den

theorem blendDen_pos (d : ℕ) : 0 < blendDen d :=
  Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Rat.den_pos _

theorem blend_bound {f : ℕ → ℝ} {R : ℝ} (hr : 0 ≤ R) (hj : j ≤ d)
    (h : ∀ n, 1 ≤ n → n ≤ d+1 → |f n| ≤ R) :
    |blend d j f| ≤ R * blendNorm d := by
  have hb : ∑ i ∈ Finset.range (d+1), |(gridWeight d j i:ℝ)| ≤ (blendNorm d:ℝ) :=
    (Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range (d+1), |(gridWeight d j i:ℝ)|)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans (Nat.le_ceil _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
    ((Finset.mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left hb hr)))
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (h _ (Nat.succ_pos _) (Finset.mem_range.mp hi)) (abs_nonneg _)

theorem blend_cong {f g : ℕ → ℝ} (hj : j ≤ d)
    (h : ∀ n, 1 ≤ n → n ≤ d+1 → Cong m q (f n) (g n)) :
    Cong m (q * blendDen d) (blend d j f) (blend d j g) := by
  apply Cong.sum
  intro i hi
  have hd : (gridWeight d j i).den ∣ blendDen d :=
    (Finset.dvd_prod_of_mem (fun i => (gridWeight d j i).den) hi).trans
      (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  have he (a : ℚ) : (a.den:ℝ)*a = a.num := by
    exact_mod_cast (Rat.den_mul_eq_num a)
  exact (h _ (Nat.succ_pos _) (Finset.mem_range.mp hi)).mul ((Cong.same (he _)).enlarge hd)

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
