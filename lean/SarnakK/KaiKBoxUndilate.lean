module

public import SarnakK.SignBridgeHorizontalPair
public import SarnakK.RaisingBridgeEnlarge

/-!
# Clearing a scalar step in an integral polynomial approximant
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

private theorem clear_dilation {ι : Type} (d s : ℕ) (P : MvPolynomial ι ℤ)
    (hp : P.totalDegree ≤ s) :
    ∃ Q : MvPolynomial ι ℤ, Q.totalDegree ≤ s ∧ dilate d Q = C ((d:ℤ)^s)*P := by
  let Q := ∑ m ∈ P.support, monomial m ((d:ℤ)^(s-m.degree) * P.coeff m)
  have hq (m : ι →₀ ℕ) : Q.coeff m = (d:ℤ)^(s-m.degree) * P.coeff m := by
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    split
    · rfl
    · rename_i h
      rw [notMem_support_iff.mp h, mul_zero]
  refine ⟨Q, (totalDegree_le_of_support_subset ?_).trans hp, ?_⟩
  · intro m hm
    by_contra h
    exact mem_support_iff.mp hm (by rw [hq, notMem_support_iff.mp h, mul_zero])
  apply MvPolynomial.ext
  intro m
  rw [coeff_dilate, hq, coeff_C_mul, ← mul_assoc, ← pow_add]
  by_cases h : m ∈ P.support
  · have hd : m.degree ≤ s := (le_totalDegree h).trans hp
    rw [Nat.add_sub_of_le hd]
  · rw [notMem_support_iff.mp h, mul_zero, mul_zero]

private def intShift (e : Coordinates K) (m : G) (P : MvPolynomial J ℤ) :=
  bind₁ (fun i => C (e m i) + X i) P

private theorem intShift_degree (e : Coordinates K) (m : G) (P : MvPolynomial J ℤ) :
    (intShift e m P).totalDegree ≤ P.totalDegree := by
  apply totalDegree_linear
  intro i
  exact (totalDegree_add _ _).trans (by rw [totalDegree_C,totalDegree_X]; decide)

private theorem intShift_eval (e : Coordinates K) (m : G) (P : MvPolynomial J ℤ) (x : V) :
    eval₂Hom (Int.castRingHom ℝ) x (intShift e m P) =
      eval₂Hom (Int.castRingHom ℝ) (rawTime e m + x) P := by
  rw [intShift, eval₂Hom_bind₁]
  have h (i : J) : eval₂Hom (Int.castRingHom ℝ) x (C (e m i) + X i) =
      (rawTime e m + x) i := by
    change eval₂ (Int.castRingHom ℝ) x (C (e m i) + X i) = _
    rw [eval₂_add, eval₂_C, eval₂_X, Pi.add_apply]
    rfl
  exact eval₂Hom_congr rfl (funext h) rfl

/-- The translated cube starts at m with step d. The input coordinates
start at a, allowing zero-based and positive-coordinate cubes alike.
Neither translation contributes to the denominator. -/
theorem clear_cube (e : Coordinates K) (a m : G) (d s : ℕ) (P : MvPolynomial J ℤ)
    (hp : P.totalDegree ≤ s) :
    ∃ Q : MvPolynomial J ℤ, Q.totalDegree ≤ s ∧ ∀ t : G,
      eval₂Hom (Int.castRingHom ℝ) (rawTime e (m + d*t)) Q =
        (d:ℝ)^s * eval₂Hom (Int.castRingHom ℝ) (rawTime e (a+t)) P := by
  obtain ⟨R,hR,h⟩ := clear_dilation d s (intShift e a P) ((intShift_degree e a P).trans hp)
  refine ⟨intShift e (-m) R, (intShift_degree _ _ _).trans hR, ?_⟩
  intro t
  rw [intShift_eval, ← map_add, neg_add_cancel_left, ← nsmul_eq_mul, map_nsmul,
    ← Nat.cast_smul_eq_nsmul ℝ, ← eval_dilate, h, map_mul, eval₂Hom_C, map_pow,
    map_natCast, intShift_eval, ← map_add]

end SarnakK.PrimeTransfer.MarkGraph
