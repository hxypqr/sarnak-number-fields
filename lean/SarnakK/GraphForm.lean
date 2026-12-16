module

public import SarnakK.GraphSecondLayer

/-!
# A two-step factor retaining the whole abelianization
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.GraphLie
open Finset LieModule LieAlgebra PrimeTransfer.MarkWave.Lifting
open scoped Classical BigOperators

variable {J E : Type} [LieRing J] [LieAlgebra ℚ J] [LieRing E] [LieAlgebra ℚ E]
variable {a b : J →ₗ⁅ℚ⁆ E}

abbrev Horizontal (E : Type) [LieRing E] [LieAlgebra ℚ E] :=
  E ⧸ (layer E 1).toSubmodule

abbrev horizontal (E : Type) [LieRing E] [LieAlgebra ℚ E] :
    E →ₗ[ℚ] Horizontal E := (layer E 1).toSubmodule.mkQ

structure StepFactor (E : Type) [LieRing E] [LieAlgebra ℚ E] where
  z : E →ₗ[ℚ] ℚ
  vanish : ∀ x ∈ layer E 2, z x = 0
  B : Horizontal E →ₗ[ℚ] Horizontal E →ₗ[ℚ] ℚ
  alternating : ∀ x, B x x = 0
  nonzero : ∃ x y, B x y ≠ 0
  bracket : ∀ x y : E, z ⁅x,y⁆ = 2 * B (horizontal E x) (horizontal E y)

theorem has_factor [LieRing.IsNilpotent E] (hn : ∃ x y : E, ⁅x,y⁆ ≠ 0) :
    Nonempty (StepFactor E) := by
  obtain ⟨f,hf⟩ := second_character hn
  obtain ⟨s,hs⟩ := (horizontal E).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _))
  have h (x : E) : x - s (horizontal E x) ∈ layer E 1 :=
    (Submodule.Quotient.eq (layer E 1).toSubmodule).mp
      (LinearMap.congr_fun hs (horizontal E x)).symm
  let B : Horizontal E →ₗ[ℚ] Horizontal E →ₗ[ℚ] ℚ :=
    LinearMap.mk₂ ℚ (fun x y => f ⁅s x,s y⁆ / 2)
      (fun x y t => by rw [map_add,add_lie,map_add,add_div])
      (fun c x t => by rw [map_smul,smul_lie,map_smul,smul_eq_mul,smul_eq_mul]; ring)
      (fun x y t => by rw [map_add,lie_add,map_add,add_div])
      (fun c x t => by rw [map_smul,lie_smul,map_smul,smul_eq_mul,smul_eq_mul]; ring)
  have hb (x y : E) : f ⁅x,y⁆ = 2 * B (horizontal E x) (horizontal E y) := by
    change _ = 2 * (f ⁅s (horizontal E x),s (horizontal E y)⁆ / 2)
    rw [hf.congr (h x) (h y)]
    ring
  refine ⟨⟨f,hf.1,B,?_,?_,hb⟩⟩
  · intro x
    change f ⁅s x,s x⁆ / 2 = 0
    simp
  · obtain ⟨x,y,hxy⟩ := hf.2
    exact ⟨_,_,fun h => hxy ((hb x y).trans (by rw [h,mul_zero]))⟩

theorem horizontal_bracket (x y : E) : horizontal E ⁅x,y⁆ = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (bracket_in_one x y)

theorem StepFactor.onto (P : StepFactor E) (x : Horizontal E) (c : ℚ) :
    ∃ v : E, horizontal E v = x ∧ P.z v = c := by
  obtain ⟨a,b,h⟩ := P.nonzero
  obtain ⟨u,rfl⟩ := (layer E 1).toSubmodule.mkQ_surjective a
  obtain ⟨v,rfl⟩ := (layer E 1).toSubmodule.mkQ_surjective b
  obtain ⟨w,rfl⟩ := (layer E 1).toSubmodule.mkQ_surjective x
  have hp : P.z ⁅u,v⁆ ≠ 0 := by
    rw [P.bracket]
    exact mul_ne_zero (by norm_num) h
  refine ⟨w + ((c-P.z w)/P.z ⁅u,v⁆) • ⁅u,v⁆, ?_,?_⟩
  · rw [map_add,map_smul,horizontal_bracket,smul_zero,add_zero]
  rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hp]
  ring

end SarnakK.GraphLie
