module

public import SarnakK.PlaneKSandersFourier

/-!
# Cost and support of the double average
-/

@[expose] public section
noncomputable section
open scoped Classical BigOperators ComplexConjugate Pointwise
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
open Real

variable {X Y : Type} [Fintype X] [Fintype Y] {n k : ℕ} {r t : ℝ}
variable {G : Type} [AddCommGroup G] [Fintype G] {A T : Finset G}

theorem rank_cost (hk : 1 ≤ k) : 128*(k*samples k + 1) ≤ 2^28*k^4 := by
  have h : 1 ≤ k^4 := Nat.one_le_pow _ _ hk
  unfold samples
  nlinarith

theorem radius_cost (hk : 1 ≤ k) :
    (↑(128*(k*samples k + 1) : ℕ):ℝ) * (2^(k+32)*(k:ℝ)^4)⁻¹ ≤ (8*2^k:ℝ)⁻¹ := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hr : (↑(128*(k*samples k + 1) : ℕ):ℝ) ≤ 2^28*(k:ℝ)^4 := by exact_mod_cast rank_cost hk
  rw [← div_eq_mul_inv,← one_div (8*2^k:ℝ),div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ 8*(2:ℝ)^k)).trans ?_
  rw [pow_add]
  nlinarith [show 0 ≤ (2:ℝ)^k*(k:ℝ)^4 by positivity]

variable [DecidableEq G]

omit [Fintype G] in
theorem smooth_center [Nonempty A] : smooth A (smooth A (indic (A+A))) 0 = 1 := by
  have h (u v : A) : indic (A+A) (0+u.val+v.val) = 1 := by
    rw [zero_add,indic,ite_eq_left (Finset.add_mem_add u.property v.property)]
  simp only [smooth,h,Fintype.expect_const]

omit [Fintype G] in
theorem smooth_support {x : G} (h : smooth A (smooth A (indic (A+A))) x ≠ 0) :
    x ∈ A+A-(A+A) := by
  by_contra hn
  have he (u v : A) : indic (A+A) (x+u.val+v.val) = 0 := by
    refine ite_eq_right fun hu => hn (Finset.mem_sub.mpr
      ⟨_,hu,_,Finset.add_mem_add u.property v.property,?_⟩)
    abel
  exact h (by simp only [smooth,he,Finset.expect_const_zero])

end SarnakK.Hecke.CoordinateInverse.Derivative.Sanders
