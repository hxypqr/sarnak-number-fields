module

public import SarnakK.SignBridgeFlatChoose
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Ordered derivatives and their first-order comparison along a line
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

abbrev Jet (ι κ : Type) := κ → (n : ℕ) → (Fin n → ι) → (ι → ℝ) → ℝ

variable {ι κ : Type} [Fintype ι] {K M : ℝ} {d n : ℕ} {P : Jet ι κ}

def Along (P : Jet ι κ) (d : ℕ) : Prop :=
  ∀ z n, n ≤ d → ∀ α u t,
    HasDerivAt (fun r : ℝ => P z n α (r • u))
      (∑ j, P z (n+1) (Fin.cons j α) (t • u) * u j) t

def Level (P : Jet ι κ) (n : ℕ) (K M : ℝ) : Prop :=
  ∀ z α u, ‖u‖ ≤ K → |P z n α u| ≤ M

def width (ι : Type) [Fintype ι] (K M : ℝ) := K + Fintype.card ι*K*M

theorem width_le (ι : Type) [Fintype ι] (hk : 0 ≤ K) (hm : 0 ≤ M) :
    K ≤ width ι K M := le_add_of_nonneg_right (by positivity)

theorem Along.linear (h : Along P d) (hn : n ≤ d) (z : κ) (α : Fin n → ι)
    (w u : ι → ℝ) (hu : ‖u‖ ≤ K)
    (hv : ∀ j x, ‖x‖ ≤ K → |P z (n+1) (Fin.cons j α) x - w j| ≤ M) :
    |P z n α u - P z n α 0 - ∑ j, w j*u j| ≤ Fintype.card ι*K*M := by
  let f := fun t : ℝ => P z n α (t • u) - t * ∑ j, w j*u j
  let g := fun t : ℝ => (∑ j, P z (n+1) (Fin.cons j α) (t • u) * u j) - ∑ j, w j*u j
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have ht := (hasDerivAt_id' t).mul_const (∑ j, w j*u j)
    rw [one_mul] at ht
    exact (h z n hn α u t).sub ht
  have hb (t : ℝ) (ht : t ∈ Set.Ico (0:ℝ) 1) :
      ‖g t‖ ≤ Fintype.card ι*K*M := by
    have hx : ‖t • u‖ ≤ K := by
      rw [norm_smul,Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg u) ht.2.le).trans hu
    unfold g
    rw [← Finset.sum_sub_distrib,Real.norm_eq_abs,mul_assoc]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← sub_mul,abs_mul,mul_comm]
    exact mul_le_mul ((Real.norm_eq_abs _).symm.le.trans ((norm_le_pi_norm _ j).trans hu))
      (hv j _ hx) (abs_nonneg _) ((norm_nonneg u).trans hu)
  have hh := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _ => (hd t).hasDerivWithinAt) hb
  simp only [f,one_smul,one_mul,zero_smul,zero_mul,sub_zero,Real.norm_eq_abs] at hh
  rwa [sub_right_comm]

end SarnakK.Flatten
