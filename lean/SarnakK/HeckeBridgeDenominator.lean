module

public import SarnakK.HeckeBridgeCongruence

/-!
# Polynomial denominator bounds independent of numerator sizes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
open MvPolynomial

variable {m q d D r : ℕ} {x y z w : ℝ}

variable {I : Type} {X Y : I → ℝ}

/-- All coefficients use a single denominator. The bound d need only
control total degree, and the number of variables is unrestricted. -/
structure Height (D d : ℕ) (P : MvPolynomial I ℚ) : Prop where
  degree : P.totalDegree ≤ d
  integral : ∀ a ∈ P.support, ∃ z : ℤ, (D:ℝ)*algebraMap ℚ ℝ (P.coeff a) = z

theorem Height.eval {P : MvPolynomial I ℚ} (h : Height D d P)
    (hxy : ∀ i, Cong m q (X i) (Y i)) :
    Cong m (D*q^d) (P.eval₂ (algebraMap ℚ ℝ) X) (P.eval₂ (algebraMap ℚ ℝ) Y) := by
  rw [eval₂_eq,eval₂_eq]
  refine Cong.sum _ fun a ha => ?_
  obtain ⟨z,hz⟩ := h.integral a ha
  have hp := Cong.prod (u := fun i => q^(a i)) a.support
    (f := fun i => X i ^ a i) (g := fun i => Y i ^ a i)
    (fun i _ => (hxy i).pow (a i))
  rw [Finset.prod_pow_eq_pow_sum] at hp
  have hd : (∑ i ∈ a.support, a i) ≤ d := (le_totalDegree ha).trans h.degree
  exact (Cong.same hz).mul (hp.enlarge (pow_dvd_pow q hd))

def PolynomialBound (D d : ℕ) (f : (I → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial I ℚ, Height D d P ∧ ∀ x, f x = P.eval₂ (algebraMap ℚ ℝ) x

theorem PolynomialBound.congr {f : (I → ℝ) → ℝ} (h : PolynomialBound D d f)
    (hxy : ∀ i, Cong m q (X i) (Y i)) :
    Cong m (D*q^d) (f X) (f Y) := by
  obtain ⟨P,hP,he⟩ := h
  rw [he,he]
  exact hP.eval hxy

theorem Cong.pair {J : Type} {A B : J → ℝ} (hxy : ∀ i, Cong m q (X i) (Y i))
    (hab : ∀ i, Cong m q (A i) (B i)) :
    ∀ i, Cong m q (Sum.elim X A i) (Sum.elim Y B i) := by
  rintro (i|j)
  · exact hxy i
  exact hab j

variable {K : Type} [Field K] [NumberField K]

theorem lattice_congr (e : Coordinates K) {a b : 𝓞 K}
    (h : reduceMod K m a = reduceMod K m b) (i : Fin (Module.finrank ℚ K)) :
    Cong m 1 (e a i:ℝ) (e b i:ℝ) := by
  obtain ⟨t,ht⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  refine ⟨e a i,e b i,by simp,by simp,e t i,?_⟩
  rw [← Pi.sub_apply,← map_sub,ht,← nsmul_eq_mul,map_nsmul,Pi.smul_apply,nsmul_eq_mul]

end Lifting
end SarnakK.PrimeTransfer.MarkWave
