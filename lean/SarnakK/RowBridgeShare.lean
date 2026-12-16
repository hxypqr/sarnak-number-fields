module

public import SarnakK.RowBridgePrimeTest
public import SarnakK.RowBridgeClipping

/-!
# The full and omitted top densities retain the same denominator
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V I J : Type} [Fintype V]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] {b t : ℝ}

def primeShare (o : Option I) (i : I) : ℝ :=
  if o = some i then 0 else (Fintype.card I : ℝ)⁻¹

theorem primeShare_nonneg (o : Option I) (i : I) : 0 ≤ primeShare o i := by
  unfold primeShare
  split <;> positivity

theorem primeShare_sum [Nonempty I] (o : Option I) :
    (∑ i, primeShare o i) = 1 - (if o.isSome then (Fintype.card I : ℝ)⁻¹ else 0) := by
  let q := (Fintype.card I : ℝ)⁻¹
  have hu : (∑ _i : I, q) = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact mul_inv_cancel₀ (by positivity)
  cases o with
  | none => simpa only [primeShare,reduceCtorEq,ite_false,Option.isSome_none,
      Bool.false_eq_true,sub_zero] using hu
  | some i =>
    have he (j : I) : primeShare (some i) j = q - (if i = j then q else 0) := by
      by_cases h : i = j <;> simp [primeShare,h,q]
    simp only [he,Finset.sum_sub_distrib,hu,Fintype.sum_ite_eq,Option.isSome_some,ite_true,q]

omit [Fintype V] [∀ i, Nonempty (Z i)] in
theorem primeDensity_all (r : ∀ i, V → Z i) (z : ∀ i, Z i) (v : V) :
    primeDensity r (primeShare none) z v = common (markVector (residueHit r) z v) := by
  rw [primeDensity,common,Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by simp [primeShare,markVector]

omit [Fintype V] [∀ i, Nonempty (Z i)] in
theorem primeDensity_rest (r : ∀ i, V → Z i) (z : ∀ i, Z i) (v : V) (p : I) :
    primeDensity r (primeShare (some p)) z v = others (markVector (residueHit r) z v) p := by
  rw [primeDensity,others,Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : p = i <;> simp [primeShare,markVector,h]

end SarnakK.RecordFit
