module

public import SarnakK.DetectKProjectRows

/-! # Polynomial bounds for clearing the dual-coordinate denominators -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Hecke NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators commutatorElement

variable {I : Type} [Fintype I] {r B H L M P T d c s q : ℕ}

variable {V W : Submodule ℝ (I → ℝ)}

theorem cast_abs {m : ℤ} (hm : m.natAbs ≤ M) : |(m:ℝ)| ≤ M := by
  have h : |m| ≤ (M:ℤ) := by rw [← Int.natCast_natAbs]; exact_mod_cast hm
  exact_mod_cast h

theorem row_norm {v : I → ℤ} (hv : Short.size B v) : ‖Short.row v‖ ≤ (B:ℝ) := by
  refine (pi_norm_le_iff_of_nonneg (by positivity : (0:ℝ) ≤ B)).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  exact cast_abs (hv i)

theorem scalar_bound {v : I → ℤ} {y : I → ℝ} {Y : ℝ} (hr : Fintype.card I ≤ r)
    (hv : Short.size B v) (hY : 0 ≤ Y) (hy : ‖y‖ ≤ Y) : |form v y| ≤ (r:ℝ)*(B*Y) := by
  change |∑ i, (v i:ℝ)*y i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, (B:ℝ)*Y := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      exact mul_le_mul (cast_abs (hv i)) (by rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ i).trans hy)
        (by positivity) (by positivity)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      gcongr

def massCost (r B H : ℕ) := (r*(H*B)+1)^r

namespace Chart
variable (D : Chart V W B H)

theorem coeff_bound {y : I → ℝ} {Y : ℝ} (hr : Fintype.card I ≤ r)
    (hY : 0 ≤ Y) (hy : ‖y‖ ≤ Y) (v : D.S) :
    |D.coeff v y| ≤ (r:ℝ)*(H*Y) := by
  rw [D.coeff_eq,abs_mul,abs_inv]
  have hh : 1 ≤ |(pairing (D.k v) v.val:ℝ)| := by
    have hn := D.active v
    exact_mod_cast (show 1 ≤ |pairing (D.k v) v.val| by rw [← Int.natCast_natAbs]; omega)
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hh)).trans
    (scalar_bound hr (D.bound v) hY hy)

theorem prod_bound (hr : Fintype.card I ≤ r) (S : Finset D.S) :
    (∏ v ∈ S, pairing (D.k v) v.val).natAbs ≤ massCost r B H := by
  have hh : |∏ v ∈ S, pairing (D.k v) v.val| ≤ ((massCost r B H):ℤ) := by
    rw [Finset.abs_prod]
    calc
      _ ≤ ∏ _ ∈ S, ((r:ℤ)*(H*B)+1) := by
        gcongr with v hv
        rw [← Int.natCast_natAbs]
        exact_mod_cast (pairing_bound hr (D.bound v) (D.small _ v.property)).trans
          (Nat.le_succ _)
      _ ≤ _ := by
        rw [Finset.prod_const,massCost,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_one]
        exact pow_le_pow_right₀ (by simp; positivity) ((Finset.card_le_univ _).trans (D.card hr))
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem translate_bound (hr : Fintype.card I ≤ r) {l : D.S → ℤ} (hl : Short.size P l) :
    Short.size (r*(P*massCost r B H*H)) (D.translate l) := by
  intro i
  suffices hh : |D.translate l i| ≤ ((r*(P*massCost r B H*H):ℕ):ℤ) by
    rw [← Int.natCast_natAbs] at hh
    exact_mod_cast hh
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : D.S, ((P*massCost r B H*H:ℕ):ℤ) := by
      apply Finset.sum_le_sum
      intro v _
      rw [← Int.natCast_natAbs,Int.natAbs_mul,Int.natAbs_mul]
      exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul (hl v) (D.prod_bound hr _)) (D.bound v i)
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_mul r]
      gcongr
      exact D.card hr

end Chart

end SarnakK.PrimeTransfer.MarkWave.OneParameter
