module

public import SarnakK.RowSignRational
public import SarnakK.RowSignPolynomialCRT

/-!
# Positive-degree column equations remove exactly the nonconstant central factors
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open OrdinaryLaw
variable {K : Type} [Field K] [NumberField K]
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Poly" => MvPolynomial (Fin (Module.finrank ℚ K)) ℤ
local notation "PolyR" => MvPolynomial (Fin (Module.finrank ℚ K)) ℝ

open Overlap
open ColourMatrix (column applyReal IntegralOver)
variable {I P S : Finset (𝓞 K)} {G : Arcs I P} {t D U : ℝ}
    {e : Coordinates K} {d r n : ℕ}

def defect (e : Coordinates K) (p q : 𝓞 K) (a b : PolyR) (D : Poly) : PolyR :=
  realPull e q a - realPull e p b - realPoly D

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 700000 in
theorem defect_adjust (e : Coordinates K) (p q : 𝓞 K) (a b : PolyR) (D X Y : Poly) :
    defect e p q (a + realPoly X) (b + realPoly Y) (adjustPoly e p q X Y D) =
      defect e p q a b D := by
  rw [defect,defect,map_add,map_add,realPull_map,realPull_map,adjustPoly]
  simp only [realPoly,map_add,map_sub]
  abel

theorem defect_block (e : Coordinates K) (p q : 𝓞 K) (a b : PolyR) (D : Poly) (d : ℕ) :
    block d (defect e p q a b D) =
      applyReal (pullMatrix e d q) (block d a) - applyReal (pullMatrix e d p) (block d b) -
        column (block d D) := by
  rw [defect,← realPull_block,← realPull_block,← realPoly_block]
  rfl

theorem clean_edge (e : Coordinates K) (p q : 𝓞 K) (a b : PolyR)
    (D : Poly) (hd : D.totalDegree ≤ d) (v w : Blocks J ℝ d)
    (he : ∀ j, applyReal (allPull e d j q) (v j) - applyReal (allPull e d j p) (w j) =
      blocks d (defect e p q a b D) j) :
    realPull e q (combine (blocks d a - v)) - realPull e p (combine (blocks d b - w)) =
      realPoly D - C (D.coeff 0:ℝ) := by
  apply blocks_ext (d := d)
  · exact (totalDegree_sub _ _).trans (max_le
      ((realPull_degree _ _ _).trans (combine_degree _))
      ((realPull_degree _ _ _).trans (combine_degree _)))
  · exact (totalDegree_sub_C_le _ _).trans ((realPoly_degree _).trans hd)
  · rw [coeff_sub,coeff_sub,realPull_zero,realPull_zero,combine_zero,combine_zero,
      realPoly_zero,coeff_zero_C,sub_self,sub_self]
  rw [blocks_sub,blocks_sub,blocks_C,sub_zero]
  funext j
  have h := he j
  rw [blocks,defect_block] at h
  simp only [Pi.sub_apply,blocks,realPull_block,realPoly_block]
  have h₁ := congrFun (blocks_combine (blocks d a - v)) j
  have h₂ := congrFun (blocks_combine (blocks d b - w)) j
  simp only [blocks,Pi.sub_apply] at h₁ h₂
  rw [h₁,h₂,ColourMatrix.applyReal_sub,ColourMatrix.applyReal_sub]
  unfold allPull at h
  rw [show ∀ x y z w : Powers J (j.val+1) → ℝ, (x-y)-(z-w) = (x-z)-(y-w) by intros; abel,h]
  abel

end SarnakK.SimLift
