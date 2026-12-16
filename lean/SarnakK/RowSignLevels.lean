module

public import SarnakK.RowSignBlocks
public import SarnakK.RowSignMultiplication
public import SarnakK.RowSignLevel
public import SarnakK.MatrixLift

/-!
# Positive-degree matrix membership is equivalent to the full polynomial level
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

def allPull (e : Coordinates K) (d : ℕ) (j : Fin d) (x : 𝓞 K) :=
  pullMatrix e (j.val+1) x

theorem allPull_colour (e : Coordinates K) (d : ℕ) (j : Fin d) :
    ColourMatrix (allPull e d j) (j.val+1) :=
  pullMatrix_colour e _

theorem pull_blocks (e : Coordinates K) (d : ℕ) (a : 𝓞 K) (P : Poly) :
    blocks d (Horizontal.pull e a P) = ColourMatrix.pull (allPull e d) a (blocks d P) := by
  funext j
  exact pullMatrix_block e (j.val+1) a P

set_option synthInstance.maxHeartbeats 100000 in
theorem pull_zero (e : Coordinates K) (a : 𝓞 K) (P : Poly) :
    (Horizontal.pull e a P).coeff 0 = P.coeff 0 := by
  have h := Horizontal.pull_eval e a P 0
  rw [map_zero,eval₂Hom_zero] at h
  exact Int.cast_injective (α := ℝ) h

variable {d : ℕ} {e : Coordinates K} {M : 𝓞 K}
    {D : MvPolynomial (Fin (Module.finrank ℚ K)) ℤ}

theorem PolyLevel.blocks_level (h : PolyLevel e d M D) :
    ColourMatrix.AtLevel (allPull e d) M (blocks d D) := by
  obtain ⟨P,_,rfl⟩ := h
  intro j
  exact ⟨blocks d P j,congrFun (pull_blocks e d M P) j⟩

theorem PolyLevel.of_blocks (hd : D.totalDegree ≤ d)
    (h : ColourMatrix.AtLevel (allPull e d) M (blocks d D)) : PolyLevel e d M D := by
  choose w hw using h
  let P : Poly := C (D.coeff 0) + combine w
  have hp : P.totalDegree ≤ d :=
    (totalDegree_add _ _).trans
      (max_le (by rw [totalDegree_C]; exact Nat.zero_le _) (combine_degree _))
  refine ⟨P,hp,blocks_ext hd ((Horizontal.pull_degree _ _ _).trans hp) ?_ ?_⟩
  · rw [pull_zero]
    unfold P
    rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,coeff_zero_C,combine_zero,add_zero]
  rw [pull_blocks]
  unfold P
  rw [blocks_add,blocks_C,zero_add,blocks_combine]
  exact funext hw

theorem PolyLevel.iff_blocks :
    PolyLevel e d M D ↔ D.totalDegree ≤ d ∧ ColourMatrix.AtLevel (allPull e d) M (blocks d D) :=
  ⟨fun h => ⟨h.degree,h.blocks_level⟩,fun h => PolyLevel.of_blocks h.1 h.2⟩

end SarnakK.SimLift
