module

public import SarnakK.VonNeumann

/-!
# Unnormalized lattice cube sums with prescribed increments
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK
open scoped Classical BigOperators ComplexConjugate

open scoped Pointwise

variable {G : Type} [AddCommGroup G]

/-- The increments carried by an edge in the current box. -/
def cubeOffsets (B : Finset G) (H : AddSubgroup G) : Finset G :=
  (B - B).filter (fun h => h ∈ H)

/-- Possible origins of an edge in the box. -/
def cubeEdge (B : Finset G) (h : G) : Finset G := B.filter (fun x => x+h ∈ B)

theorem mem_cubeEdge (B : Finset G) (x h : G) :
    x ∈ cubeEdge B h ↔ x ∈ B ∧ x+h ∈ B :=
  Finset.mem_filter

theorem mem_cubeOffsets (B : Finset G) (H : AddSubgroup G) (h : G) :
    h ∈ cubeOffsets B H ↔ (cubeEdge B h).Nonempty ∧ h ∈ H := by
  rw [cubeOffsets,Finset.mem_filter]
  refine and_congr_left' ?_
  rw [Finset.mem_sub]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨y,(mem_cubeEdge _ _ _).mpr ⟨hy,by rwa [add_sub_cancel]⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨hu,hv⟩ := (mem_cubeEdge _ _ _).mp hx
    exact ⟨x+h,hv,x,hu,add_sub_cancel_left _ _⟩

/-- Exact counting measure, without division by the number of available
origins or by the size of any of the offset sets. -/
def restrictedCubeSum (B : Finset G) : List (AddSubgroup G) → (G → ℂ) → ℝ
  | [], f => (∑ x ∈ B, f x).re
  | H :: L, f => ∑ h ∈ cubeOffsets B H,
      restrictedCubeSum (cubeEdge B h) L (multiplicativeDiff f h)

theorem restrictedCubeSum_nil (B : Finset G) (f : G → ℂ) :
    restrictedCubeSum B [] f = (∑ x ∈ B, f x).re := rfl

theorem restrictedCubeSum_cons (B : Finset G) (H : AddSubgroup G)
    (L : List (AddSubgroup G)) (f : G → ℂ) :
    restrictedCubeSum B (H :: L) f = ∑ h ∈ cubeOffsets B H,
      restrictedCubeSum (cubeEdge B h) L (multiplicativeDiff f h) := by
  rw [restrictedCubeSum]

theorem restrictedCubeSum_empty (L : List (AddSubgroup G)) (f : G → ℂ) :
    restrictedCubeSum ∅ L f = 0 := by
  cases L with
  | nil => simp [restrictedCubeSum_nil]
  | cons H L => simp [restrictedCubeSum_cons,cubeOffsets]

end SarnakK
