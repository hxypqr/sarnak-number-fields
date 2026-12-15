module

public import SarnakK.RobustPaths

/-!
# Threshold the bounded comparison kernel

In the spectral argument the auxiliary kernel F comes from the square
of the truncated operator. This module starts with its bounds and the
rectangle inequality. The threshold, robust set and four-step estimate
are derived here rather than assumed as separate inputs.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RobustSet
open scoped Classical BigOperators

variable {V : Type} [Fintype V]

def columns (F : V → V → ℝ) (h : ℝ) (w : V) : Finset V :=
  Finset.univ.filter fun x => h ≤ F x w

theorem column_density {m h κ : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (hh : 0 ≤ h) (F : V → V → ℝ) (hF : ∀ x w, F x w ≤ 1)
    (hdense : 4 * κ + h ≤ m * ∑ w, m * ∑ x, F x w) :
    4 * κ ≤ m * ∑ w, mass m (columns F h w) := by
  have hb (w : V) : m * (∑ x, F x w) ≤ h + mass m (columns F h w) := by
    calc
      _ ≤ m * ∑ x, (h + if h ≤ F x w then (1 : ℝ) else 0) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) hm
        split
        · exact (hF x w).trans (le_add_of_nonneg_left hh)
        · rename_i hn
          rw [add_zero]
          exact (not_le.mp hn).le
      _ = (m * Fintype.card V) * h + mass m (columns F h w) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_add, ← mul_assoc]
        rfl
      _ ≤ _ := add_le_add (mul_le_of_le_one_left hh hcap) le_rfl
  have hu := hdense.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun w _ => hb w) hm)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, mul_add,
    ← mul_assoc] at hu
  linarith only [hu, mul_le_of_le_one_left hh hcap]

theorem column_rectangle {m h : ℝ} (hm : 0 ≤ m) (F : V → V → ℝ)
    (hF : ∀ x w, 0 ≤ F x w) (S Z : Finset V) :
    h * (m * ∑ w ∈ Z, mass m (S ∩ columns F h w)) ≤
      m * ∑ w ∈ Z, m * ∑ x ∈ S, F x w := by
  rw [mul_left_comm h m]
  refine mul_le_mul_of_nonneg_left ?_ hm
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  let B := S ∩ columns F h w
  calc
    _ = m * ∑ _x ∈ B, h := by
      rw [Finset.sum_const, nsmul_eq_mul, mass]
      unfold B
      ring
    _ ≤ m * ∑ x ∈ B, F x w := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).2) hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hx => (Finset.mem_inter.mp hx).1) (fun x _ _ => hF x w)) hm

/-- Finite form of the robust path bound. In particular the size
parameter κ can be fixed before choosing σ. -/
theorem paths_of_kernel {m κ σ h ε : ℝ} (hm : 0 ≤ m) (hcap : m * Fintype.card V ≤ 1)
    (hκ : 0 < κ) (hσ : 0 < σ) (hh : 0 ≤ h)
    (T : V → V → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hsym : ∀ x y, T x y = T y x)
    (F : V → V → ℝ) (hF : ∀ x w, 0 ≤ F x w ∧ F x w ≤ 1)
    (hdense : 4 * κ + h ≤ m * ∑ w, m * ∑ x, F x w)
    (hrect : ∀ S Z : Finset V, (m * ∑ w ∈ Z, m * ∑ x ∈ S, F x w) ≤
      m * (∑ w ∈ Z, two m T S w) + ε) :
    ∃ A : Finset V, κ ≤ mass m A ∧ ∀ S ⊆ A, ∀ S' ⊆ A,
      σ ≤ mass m S → σ ≤ mass m S' →
      (max 0 (h * ((κ * σ ^ 2 / 100) * σ ^ 2 / 2) - 2 * ε)) ^ 2 ≤
        m * ∑ x ∈ S, step m T (step m T (two m T S')) x :=
  four_paths hm hcap hκ hσ hh T hT hsym (columns F h)
    (column_density hm hcap hh F (fun x w => (hF x w).2) hdense)
    (fun S Z => (column_rectangle hm F (fun x w => (hF x w).1) S Z).trans (hrect S Z))

end SarnakK.RobustSet
