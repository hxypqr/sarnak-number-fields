module

public import SarnakK.IntegralForms

/-!
# Interpolation from integer multiples on a ray

The nodes are 0, r, ..., d r. Each factor of a Lagrange basis
polynomial is bounded by d+1 on the interval [-r,r]. Thus the cost
of passing from a sublattice to a point on the original ray is
uniform in the positive integer spacing r.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open Polynomial
open scoped BigOperators

def rayCost (d : ℕ) : ℝ := ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ d

theorem rayCost_nonneg (d : ℕ) : 0 ≤ rayCost d := by
  unfold rayCost
  positivity

theorem ray_node_gap {i j : ℕ} (hne : j ≠ i) (r : ℕ) :
    (r : ℝ) ≤ |(i : ℝ) * r - (j : ℝ) * r| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have h' : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    refine le_trans ?_ (le_abs_self _)
    linarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  · have h' : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt h
    refine le_trans ?_ (neg_le_abs _)
    linarith only [mul_le_mul_of_nonneg_right h' (Nat.cast_nonneg r : (0 : ℝ) ≤ r)]

theorem ray_factor {d r i j : ℕ} (hr : 0 < r) (hne : j ≠ i) (hj : j ≤ d)
    {x : ℝ} (hx : |x| ≤ r) :
    |(Lagrange.basisDivisor ((i : ℝ) * r) ((j : ℝ) * r)).eval x| ≤ (d : ℝ) + 1 := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hgap := ray_node_gap hne r
  have hj' : (j : ℝ) ≤ (d : ℝ) := by exact_mod_cast hj
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    mul_comm _ (x - (j : ℝ) * r), ← div_eq_mul_inv, abs_div, div_le_iff₀ (hr'.trans_le hgap)]
  refine le_trans (abs_sub _ _) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ (d : ℝ) + 1))
  rw [abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) * r)]
  linarith only [hx, mul_le_mul_of_nonneg_right hj' hr'.le]

theorem ray_basis {d r i : ℕ} (hr : 0 < r) (hi : i ∈ Finset.range (d+1))
    {x : ℝ} (hx : |x| ≤ r) :
    |(Lagrange.basis (Finset.range (d+1)) (fun j : ℕ => (j : ℝ) * r) i).eval x| ≤
      ((d : ℝ) + 1) ^ d := by
  change |(evalRingHom x) (Lagrange.basis (Finset.range (d+1))
    (fun j : ℕ => (j : ℝ) * r) i)| ≤ _
  rw [Lagrange.basis, map_prod, Finset.abs_prod]
  calc
    _ ≤ ∏ _j ∈ (Finset.range (d+1)).erase i, ((d : ℝ) + 1) := by
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j hj => ?_
      obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
      exact ray_factor hr hne (Nat.le_of_lt_succ (Finset.mem_range.mp hj')) hx
    _ = _ := by rw [Finset.prod_const, Finset.card_erase_of_mem hi, Finset.card_range, Nat.add_sub_cancel]

theorem ray_interval {d r : ℕ} {H x : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    (P : Polynomial ℝ) (hd : P.natDegree ≤ d)
    (h : ∀ i : ℕ, i ≤ d → |P.eval ((i : ℝ) * r)| ≤ H) (hx : |x| ≤ r) :
    |P.eval x| ≤ rayCost d * H := by
  let s := Finset.range (d+1)
  let v (i : ℕ) := (i : ℝ) * r
  have hv : Set.InjOn v ↑s := by
    intro i _ j _ he
    have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
    exact Nat.cast_injective (mul_right_cancel₀ hr'.ne' he)
  have hcard : P.natDegree < s.card := by
    rw [show s.card = d + 1 from Finset.card_range _]
    exact Nat.lt_succ_of_le hd
  have hdeg : P.degree < (s.card : WithBot ℕ) := by
    have hle : P.degree ≤ (P.natDegree : WithBot ℕ) := by apply degree_le_natDegree
    exact hle.trans_lt (by exact_mod_cast hcard)
  have he := Lagrange.eq_interpolate (f := P) (s := s) (v := v) hv hdeg
  calc
    _ = |(evalRingHom x) (Lagrange.interpolate s v fun i => P.eval (v i))| :=
      congrArg (fun Q : Polynomial ℝ => |Q.eval x|) he
    _ ≤ ∑ _i ∈ s, H * ((d : ℝ) + 1) ^ d := by
      rw [Lagrange.interpolate_apply, map_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      change |(C (P.eval (v i)) * Lagrange.basis s v i).eval x| ≤ _
      rw [eval_mul, eval_C, abs_mul]
      exact mul_le_mul (h i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        (ray_basis hr hi hx) (abs_nonneg _) hH
    _ = _ := by
      unfold s rayCost
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
      ring

theorem ray_bound {d r : ℕ} {H : ℝ} (hr : 0 < r) (hH : 0 ≤ H)
    (P : Polynomial ℝ) (hd : P.natDegree ≤ d)
    (h : ∀ i : ℕ, i ≤ d → |P.eval ((i : ℝ) * r)| ≤ H) :
    |P.eval 1| ≤ rayCost d * H := by
  apply ray_interval hr hH P hd h
  rw [abs_one]
  exact_mod_cast (show 1 ≤ r from hr)

end SarnakK.Forms
