module

public import SarnakK.PlaneKLieHeight

/-!
# Clearing denominators in a polynomial with a common coefficient bound
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open MvPolynomial
open scoped Classical BigOperators

theorem integer_polynomial {σ : Type} {D n : ℕ} {p : MvPolynomial σ ℚ}
    (h : Cost D n p) :
    ∃ P : MvPolynomial σ ℤ, P.totalDegree ≤ p.totalDegree ∧
      (∀ w, (P.coeff w).natAbs ≤ (D^n)^2) ∧ ∀ x : σ → ℝ,
      ((D^n:ℕ):ℝ) * p.eval₂ (algebraMap ℚ ℝ) x = P.eval₂ (Int.castRingHom ℝ) x := by
  have hs (w : σ →₀ ℕ) : ∃ z : ℤ, ((D^n:ℕ):ℚ) * p.coeff w = z ∧ z.natAbs ≤ (D^n)^2 := h w
  choose z hz hb using hs
  let P : MvPolynomial σ ℤ := ∑ w ∈ p.support, monomial w (z w)
  refine ⟨P,?_,?_,?_⟩
  · exact (totalDegree_finsetSum ..).trans (Finset.sup_le fun w hw =>
      (totalDegree_monomial_le ..).trans (le_totalDegree hw))
  · intro w
    simp only [P,coeff_sum,coeff_monomial,Finset.sum_ite_eq']
    split
    · exact hb w
    simp
  intro x
  unfold P
  rw [eval₂_sum,eval₂_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [eval₂_monomial,← mul_assoc]
  have he := congrArg (algebraMap ℚ ℝ) (hz w)
  rw [map_mul,map_natCast,map_intCast] at he
  rw [he]
  rfl

end SarnakK.Hecke.CoordinateInverse.Lie
