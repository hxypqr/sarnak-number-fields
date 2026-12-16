module

public import SarnakK.GraphGeneration

/-!
# A rational character of the second layer modulo third commutators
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

theorem lower_stabilizes (k : ℕ) (h : layer E k ≤ layer E (k+1)) (n : ℕ) :
    layer E k ≤ layer E (k+n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    apply le_trans h
    rw [← Nat.add_assoc,layer,layer,lowerCentralSeries_succ,lowerCentralSeries_succ]
    exact (LieSubmodule.lie_le_iff _ _ _).mpr fun _ hx _ hy =>
      LieSubmodule.lie_mem_lie hx (ih hy)

theorem bracket_in_one (x y : E) : ⁅x,y⁆ ∈ layer E 1 :=
  bracket_layer (k := 0) x (by rw [layer,lowerCentralSeries_zero]; exact LieSubmodule.mem_top y)

theorem second_layer_strict [LieRing.IsNilpotent E] (hn : ∃ x y : E, ⁅x,y⁆ ≠ 0) :
    ¬layer E 1 ≤ layer E 2 := by
  intro h
  obtain ⟨k,hk⟩ := (LieModule.isNilpotent_iff ℚ E E).mp (inferInstance : LieModule.IsNilpotent E E)
  obtain ⟨x,y,hxy⟩ := hn
  have hm := lower_stabilizes 1 h k (bracket_in_one x y)
  rw [Nat.add_comm,layer,lowerCentralSeries_succ,hk] at hm
  have hb : ⁅(⊤ : LieIdeal ℚ E),(⊥ : LieIdeal ℚ E)⁆ ≤ (⊥ : LieIdeal ℚ E) :=
    LieSubmodule.lie_le_right _ _
  exact hxy ((LieSubmodule.mem_bot _).mp (hb hm))

def SecondCharacter (f : E →ₗ[ℚ] ℚ) : Prop :=
  (∀ x ∈ layer E 2, f x = 0) ∧ ∃ x y : E, f ⁅x,y⁆ ≠ 0

theorem second_character [LieRing.IsNilpotent E] (hn : ∃ x y : E, ⁅x,y⁆ ≠ 0) :
    ∃ f : E →ₗ[ℚ] ℚ, SecondCharacter f := by
  obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp
    (show ¬(layer E 1 : Set E) ⊆ (layer E 2 : Set E) from second_layer_strict hn)
  have hnot : z ∉ (layer E 2).toSubmodule := hz'
  obtain ⟨f,hf,hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  refine ⟨f,?_,?_⟩
  · intro x hx
    have hm : f x ∈ (layer E 2).toSubmodule.map f := ⟨x,hx,rfl⟩
    rwa [hker,Submodule.mem_bot] at hm
  by_contra! h
  have hle : (layer E 1).toSubmodule ≤ LinearMap.ker f := by
    rw [layer,lowerCentralSeries_succ,LieSubmodule.lieIdeal_oper_eq_linear_span']
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x,_,y,_,rfl⟩
    exact h x y
  exact hf (hle hz)

theorem SecondCharacter.vanish {f : E →ₗ[ℚ] ℚ} (hf : SecondCharacter f)
    {y : E} (hy : y ∈ layer E 1) (x : E) : f ⁅x,y⁆ = 0 :=
  hf.1 _ (bracket_layer x hy)

theorem SecondCharacter.congr {f : E →ₗ[ℚ] ℚ} (hf : SecondCharacter f)
    {x y a b : E} (hx : x-a ∈ layer E 1) (hy : y-b ∈ layer E 1) :
    f ⁅x,y⁆ = f ⁅a,b⁆ := by
  have h₁ := hf.vanish hx y
  rw [← lie_skew y (x-a),sub_lie,map_neg,map_sub] at h₁
  have h₂ := hf.vanish hy a
  rw [lie_sub,map_sub] at h₂
  linarith

end SarnakK.GraphLie
