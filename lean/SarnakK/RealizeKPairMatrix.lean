module

public import SarnakK.RealizeKPairBlocks

/-!
# A rational matrix for the graph isomorphism

An invertible coordinate projection lets us solve for the other
coordinate by Cramer's rule with a common bounded denominator.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev Matrix GraphLie
open scoped Classical BigOperators

variable {I : Type} [Fintype I] [DecidableEq I] {B : ℕ}

theorem integer_det (C : Matrix I I ℤ) (hi : Function.Injective (integerRows C).mulVec) :
    C.det ≠ 0 := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hi)
  change IsUnit ((Int.castRingHom ℝ).mapMatrix C).det at hu
  rw [← RingHom.map_det] at hu
  exact fun hz => hu.ne_zero (by rw [hz,map_zero])

theorem graph_matrix (A C : Matrix I I ℤ) (hi : Function.Injective (integerRows C).mulVec)
    (hb : 1 ≤ B) (ha : ∀ i k, (A i k).natAbs ≤ B) (hc : ∀ i k, (C i k).natAbs ≤ B) :
    ∃ P : Matrix I I ℚ, HasHeight P (heightCost (Fintype.card I) B) ∧
      realRows P * integerRows C = integerRows A := by
  let ι := (Int.castRingHom ℚ).mapMatrix (m := I)
  let P := ι A * (ι C)⁻¹
  have hd := integer_det C hi
  have hu : IsUnit (ι C).det := by
    apply isUnit_iff_ne_zero.mpr
    unfold ι
    rw [← RingHom.map_det]
    simpa using hd
  have he : P * ι C = ι A := by
    unfold P
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  have hcast (X : Matrix I I ℤ) : realRows (ι X) = integerRows X := by
    ext i k
    simp [realRows_apply,ι,integerRows]
  refine ⟨P,graph_height P A C he hd hb ha hc,?_⟩
  rw [← hcast,← hcast,← realRows_mul,he]

end SarnakK.PrimeTransfer.MarkWave.NilPair
