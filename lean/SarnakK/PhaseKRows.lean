module

public import SarnakK.RaisingBridgeHorizontalForm
public import SarnakK.MixedKSlab

/-!
# Pulling a small integer combination of logarithmic rows back to a horizontal form
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Malcev MvPolynomial MixedCentral
open scoped Classical BigOperators

namespace HorizontalRows

variable {ι : Type} {r t d U N : ℕ}
    {p : Presentation} {M : Realization p}

def combine (w : Fin r → ℤ) (P : Fin r → MvPolynomial ι ℤ) :=
  ∑ i, C (w i) * P i

theorem degree (w : Fin r → ℤ) {P : Fin r → MvPolynomial ι ℤ}
    (h : ∀ i, (P i).totalDegree ≤ t) : (combine w P).totalDegree ≤ t := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul ..).trans (by rw [totalDegree_C,zero_add]; exact h i)

theorem evaluate (w : Fin r → ℤ) (P : Fin r → MvPolynomial ι ℤ) (x : ι → ℝ) :
    eval₂Hom (Int.castRingHom ℝ) x (combine w P) =
      ∑ i, (w i:ℝ)*eval₂Hom (Int.castRingHom ℝ) x (P i) := by
  rw [combine,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,eval₂Hom_C]
  rfl

theorem scalar_bound {w : Fin r → ℤ} {K L : ℝ} (hw : ∀ i, |(w i:ℝ)| ≤ K)
    {f : Fin r → ℝ} (hf : ∀ i, |f i| ≤ L) :
    |∑ i, (w i:ℝ)*f i| ≤ r*K*L := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  apply le_trans (b := ∑ _i : Fin r, K*L)
  · apply Finset.sum_le_sum
    intro i _
    rw [abs_mul]
    exact mul_le_mul (hw i) (hf i) (abs_nonneg _) ((abs_nonneg _).trans (hw i))
  simp [mul_assoc]

structure System (M : Realization p) (r t U : ℕ) where
  row : Fin r → HorizontalForm M t U
  independent : ∀ w : Fin r → ℤ, w ≠ 0 → combine w (fun i => (row i).P) ≠ 0

variable (A : System M r t U) {w : Fin r → ℤ} {K : ℝ}

def System.form (A : System M r t U) (hw : w ≠ 0)
    (hk : ∀ i, |(w i:ℝ)| ≤ K) (hn : r*K*U ≤ (N:ℝ)) : HorizontalForm M t N where
  P := combine w fun i => (A.row i).P
  degree := degree _ fun i => (A.row i).degree
  nz := A.independent _ hw
  add := by
    intro x y
    simp only [evaluate,fun i => (A.row i).add x y,mul_add,Finset.sum_add_distrib]
  height := by
    intro m
    have ha (i) : |((A.row i).P.coeff m:ℝ)| ≤ U := by
      rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
      exact Nat.cast_le.mpr ((A.row i).height m)
    have h := (scalar_bound hk ha).trans hn
    rw [combine,coeff_sum]
    simp only [coeff_C_mul]
    rw [← Nat.cast_le (α:=ℝ),← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sum]
    simp only [Int.cast_mul]
    exact h

theorem System.value (A : System M r t U) (hw : w ≠ 0)
    (hk : ∀ i, |(w i:ℝ)| ≤ K) (hn : r*K*U ≤ (N:ℝ)) (x : M.G) :
    (A.form hw hk hn).value x = ∑ i, (w i:ℝ)*(A.row i).value x := by
  simp only [HorizontalForm.value,HorizontalForm.realPoly,eval_map]
  exact evaluate _ _ _

end HorizontalRows
end SarnakK.PrimeTransfer
