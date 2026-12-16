module

public import SarnakK.HeckeBridgeKernelRank

/-!
# Horizontal generation in a rational nilpotent Lie algebra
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

/-- A form on the abelianization vanishing on the projected subgroup. -/
def Obstruction (a : J →ₗ⁅ℚ⁆ E) : Prop :=
  ∃ f : E →ₗ[ℚ] ℚ, f ≠ 0 ∧ (∀ x y : E, f ⁅x,y⁆ = 0) ∧ ∀ j, f (a j) = 0

abbrev layer (E : Type) [LieRing E] [LieAlgebra ℚ E] (k : ℕ) : LieIdeal ℚ E :=
  lowerCentralSeries ℚ E E k

theorem bracket_layer (x : E) {y : E} {k : ℕ} (h : y ∈ layer E k) :
    ⁅x,y⁆ ∈ layer E (k+1) := by
  rw [layer,lowerCentralSeries_succ]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top x) h

theorem bracket_decompose {k : ℕ} (h : ∀ x, ∃ u, x - a u ∈ layer E k)
    (x y : E) : ∃ u, ⁅x,y⁆ - a u ∈ layer E (k+1) := by
  obtain ⟨i,hi⟩ := h x
  obtain ⟨j,hj⟩ := h y
  refine ⟨⁅i,j⁆,?_⟩
  have h₁ := (layer E (k+1)).neg_mem (bracket_layer y hi)
  have h₂ := bracket_layer (a i) hj
  rw [lie_skew,sub_lie] at h₁
  rw [lie_sub] at h₂
  rw [LieHom.map_lie,← sub_add_sub_cancel ⁅x,y⁆ ⁅a i,y⁆ ⁅a i,a j⁆]
  exact (layer E (k+1)).add_mem h₁ h₂

theorem iterate_generation (ha : ¬Obstruction a) (k : ℕ) :
    ∀ x : E, ∃ u, x - a u ∈ layer E k := by
  induction k with
  | zero =>
    exact fun x => ⟨0,by rw [layer,lowerCentralSeries_zero]; exact LieSubmodule.mem_top _⟩
  | succ k ih =>
    let V := LinearMap.range a.toLinearMap ⊔ (layer E (k+1)).toSubmodule
    have ht : V = ⊤ := by
      by_contra hn
      obtain ⟨f,hf,hV⟩ := V.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hn)
      have hm (x : E) (u : J) (hx : x - a u ∈ layer E (k+1)) : f x = 0 := by
        apply LinearMap.mem_ker.mp
        apply hV
        exact Submodule.mem_sup.mpr ⟨a u,⟨u,rfl⟩,x-a u,hx,by abel⟩
      apply ha
      refine ⟨f,hf,?_,fun u => hm (a u) u (by rw [sub_self]; exact zero_mem _)⟩
      intro x y
      obtain ⟨u,hu⟩ := bracket_decompose ih x y
      exact hm _ u hu
    intro x
    have hx : x ∈ V := ht.symm ▸ (Submodule.mem_top : x ∈ (⊤ : Submodule ℚ E))
    obtain ⟨_,⟨u,rfl⟩,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨u,by change a u + z - a u ∈ _; rwa [add_sub_cancel_left]⟩

theorem onto_of_no_obstruction [LieRing.IsNilpotent E] (ha : ¬Obstruction a) :
    Function.Surjective a := by
  obtain ⟨k,hk⟩ := (LieModule.isNilpotent_iff ℚ E E).mp (inferInstance : LieModule.IsNilpotent E E)
  intro x
  obtain ⟨u,hu⟩ := iterate_generation ha k x
  rw [layer,hk,LieSubmodule.mem_bot,sub_eq_zero] at hu
  exact ⟨u,hu.symm⟩

end SarnakK.GraphLie
