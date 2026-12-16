module

public import SarnakK.HeckeBridgeSplitBounds

/-! # An adapted basis drawn from three nested generating families -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Transport
open NumberField Filter Interpolation Malcev Hecke OrdinaryLaw
open scoped Classical BigOperators

namespace Plane
open Module

variable {U X : Type} [AddCommGroup X] [Module ℝ X]

structure Adapted (g : U → X) (S T W : Set U) where
  indices : Set U
  sub : indices ⊆ W
  basis : Basis indices ℝ X
  value : ∀ i, basis i = g i.val
  first : ∀ i, i.val ∉ S → ∀ u ∈ S, basis.coord i (g u) = 0
  second : ∀ i, i.val ∉ T → ∀ u ∈ T, basis.coord i (g u) = 0

theorem external_zero {g : U → X} {S Z B : Set U}
    (b : Basis B ℝ X) (hb : ∀ i, b i = g i.val)
    (hz : Z ⊆ B) (hs : Z ⊆ S)
    (h : g '' S ⊆ Submodule.span ℝ (g '' Z)) (i : B) (hi : i.val ∉ S)
    (u : U) (hu : u ∈ S) : b.coord i (g u) = 0 := by
  have hker : Submodule.span ℝ (g '' Z) ≤ LinearMap.ker (b.coord i) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z,hz',rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,← hb ⟨z,hz hz'⟩,Basis.coord_apply,Basis.repr_self]
    have he : (⟨z,hz hz'⟩ : B) ≠ i := fun h' => hi (congrArg Subtype.val h' ▸ hs hz')
    simp [Ne.symm he]
  exact hker (h (Set.mem_image_of_mem g hu))

theorem adapted {g : U → X} {S T W : Set U} (hs : S ⊆ T) (ht : T ⊆ W)
    (hw : ⊤ ≤ Submodule.span ℝ (g '' W)) : Nonempty (Adapted g S T W) := by
  obtain ⟨Z,hz,_,h₁,hZ⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ g) (Set.empty_subset S)
  obtain ⟨Y,hy,hzy,h₂,hY⟩ := exists_linearIndepOn_extension hZ (hz.trans hs)
  obtain ⟨B,hb,hyb,h₃,hB⟩ := exists_linearIndepOn_extension hY (hy.trans ht)
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range fun i : B => g i.val) := by
    rw [show Set.range (fun i : B => g i.val) = g '' B by ext; simp]
    exact hw.trans (Submodule.span_le.mpr h₃)
  let b := Basis.mk hB.linearIndependent hsp
  have he (i : B) : b i = g i.val := Basis.mk_apply _ _ _
  exact ⟨⟨B,hb,b,he,external_zero b he (hzy.trans hyb) hz h₁,external_zero b he hyb hy h₂⟩⟩

end Plane
end SarnakK.PrimeTransfer.MarkWave.Lifting.Transport