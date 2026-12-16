module

public import SarnakK.GraphForm

/-!
# Passing a product comparison to the two-step law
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

def BCHModThird (x y z : E) : Prop :=
  z - (x+y+(2:ℚ)⁻¹ • ⁅x,y⁆) ∈ layer E 2

def StepFactor.proj (P : StepFactor E) (x : E) := (horizontal E x, P.z x)

def StepFactor.mul (P : StepFactor E) (x y : Horizontal E × ℚ) :=
  (x.1+y.1, x.2+y.2+P.B x.1 y.1)

theorem StepFactor.product (P : StepFactor E) {x y z : E} (h : BCHModThird x y z) :
    P.proj z = P.mul (P.proj x) (P.proj y) := by
  have ht : layer E 2 ≤ layer E 1 := LieSubmodule.lie_le_right _ _
  have hp : horizontal E (z - (x+y+(2:ℚ)⁻¹ • ⁅x,y⁆)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (ht h)
  rw [map_sub,map_add,map_add,map_smul,horizontal_bracket,smul_zero,add_zero,sub_eq_zero] at hp
  have hc := P.vanish _ h
  rw [map_sub,map_add,map_add,map_smul,P.bracket,smul_eq_mul] at hc
  apply Prod.ext
  · exact hp
  · change P.z z = P.z x + P.z y + P.B (horizontal E x) (horizontal E y)
    linarith

theorem StepFactor.comparison (P : StepFactor E) {a b x y c : E}
    (hl : BCHModThird a y c) (hr : BCHModThird c b x) :
    P.proj x = P.mul (P.mul (P.proj a) (P.proj y)) (P.proj b) := by
  rw [P.product hr,P.product hl]

theorem horizontal_pullback (φ : E ≃ₗ⁅ℚ⁆ E) {f : E →ₗ[ℚ] ℚ}
    (hf : f ≠ 0) (ha : ∀ x y : E, f ⁅x,y⁆ = 0) :
    f.comp φ.toLinearEquiv.toLinearMap ≠ 0 ∧
      ∀ x y : E, f (φ ⁅x,y⁆) = 0 := by
  constructor
  · intro h
    apply hf
    ext x
    obtain ⟨a,rfl⟩ := φ.surjective x
    exact LinearMap.congr_fun h a
  intro x y
  rw [LieEquiv.map_lie]
  exact ha _ _

end SarnakK.GraphLie
