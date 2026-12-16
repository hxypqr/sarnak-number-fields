module

public import SarnakK.HeckeBridgeKernel

/-!
# Central directions in rational Lie algebras and strict kernel descent
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

section Rational

variable {E : Type} [LieRing E] [LieAlgebra ℚ E] [LieRing.IsNilpotent E]

theorem central_direction (I : LieIdeal ℚ E) (hI : I ≠ ⊥) :
    ∃ z : E, z ∈ I ∧ z ≠ 0 ∧ ∀ x : E, ⁅x,z⁆ = 0 := by
  have : Nontrivial I := (LieSubmodule.nontrivial_iff_ne_bot ℚ E E).mpr hI
  have : LieModule.IsNilpotent E I := by
    obtain ⟨k,hk⟩ := (LieModule.isNilpotent_iff_exists_ucs_eq_top ℚ).mp
      (inferInstance : LieModule.IsNilpotent E E)
    exact I.isNilpotent_iff_exists_self_le_ucs.mpr ⟨k,by rw [hk]; exact le_top⟩
  have := LieModule.nontrivial_max_triv_of_isNilpotent ℚ E I
  obtain ⟨z,hz⟩ := exists_ne (0 : LieModule.maxTrivSubmodule ℚ E I)
  refine ⟨z.val.val,z.val.property,fun h => hz (Subtype.ext (Subtype.ext h)),?_⟩
  intro x
  have h := (LieModule.mem_maxTrivSubmodule ℚ E I _).mp z.property x
  exact congrArg Subtype.val h

end Rational

section Dimensions
variable {R V W U : Type} [Field R] [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    [AddCommGroup W] [Module R W] [AddCommGroup U] [Module R U]

theorem subgroup_drop (φ : V →ₗ[R] U) (ι : W →ₗ[R] V)
    (hi : Function.Injective ι) {z : V} (hz : φ z = 0) (hout : z ∉ LinearMap.range ι) :
    Module.finrank R (LinearMap.ker (φ.comp ι)) < Module.finrank R (LinearMap.ker φ) := by
  let E := LinearMap.ker (φ.comp ι)
  let j : E →ₗ[R] V := ι.comp E.subtype
  have hj : Function.Injective j := hi.comp Subtype.val_injective
  have h : LinearMap.range j < LinearMap.ker φ := by
    refine lt_of_le_not_ge ?_ ?_
    · rintro x ⟨v,rfl⟩
      exact v.property
    intro he
    obtain ⟨v,hv⟩ := he (LinearMap.mem_ker.mpr hz)
    exact hout ⟨v,hv⟩
  exact (LinearMap.finrank_range_of_inj hj).symm.trans_lt (Submodule.finrank_lt_finrank_of_lt h)

theorem quotient_drop (φ : W →ₗ[R] U) (π : V →ₗ[R] W)
    (hπ : Function.Surjective π) {z : V} (hz : π z = 0) (hn : z ≠ 0) :
    Module.finrank R (LinearMap.ker φ) < Module.finrank R (LinearMap.ker (φ.comp π)) := by
  let E := LinearMap.ker (φ.comp π)
  let j : E →ₗ[R] W := π.comp E.subtype
  have hr : LinearMap.range j = LinearMap.ker φ := by
    ext x
    constructor
    · rintro ⟨v,rfl⟩
      exact v.property
    intro hx
    obtain ⟨v,rfl⟩ := hπ x
    exact ⟨⟨v,hx⟩,rfl⟩
  have hz' : z ∈ E := by
    rw [LinearMap.mem_ker,LinearMap.comp_apply,hz,map_zero]
  let x : E := ⟨z,hz'⟩
  have h₀ : j x = 0 := hz
  have : Nontrivial (LinearMap.ker j) :=
    ⟨⟨⟨x,LinearMap.mem_ker.mpr h₀⟩,0,fun h => hn
      (congrArg (fun w : LinearMap.ker j => w.val.val) h)⟩⟩
  have hp : 0 < Module.finrank R (LinearMap.ker j) := Module.finrank_pos
  rw [← hr]
  exact (Nat.lt_add_of_pos_right hp).trans_eq (LinearMap.finrank_range_add_finrank_ker j)

end Dimensions

end Lifting
end SarnakK.PrimeTransfer.MarkWave
