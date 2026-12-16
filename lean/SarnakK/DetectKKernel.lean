module

public import SarnakK.DetectKAdaptedOrbit

/-! # The resonant subgroup and its supporting directions -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L B P r : ℕ} (A : X.CentralData s M)
local notation "dK" => Module.finrank ℚ K
local notation "𝕋" => AddCircle (1:ℝ)


variable (hc : ∀ x y : X.G, Commute x y)

def kernel (k : X.I → ℤ) : Subgroup X.G where
  carrier := {x | form k (A.firstKind x) = 0}
  one_mem' := by change form k (A.firstKind 1) = 0; rw [A.first_zero,map_zero]
  inv_mem' := by
    intro x hx
    change form k (A.firstKind x) = 0 at hx
    change form k (A.firstKind x⁻¹) = 0
    rw [A.first_inv,map_neg,hx,neg_zero]
  mul_mem' := by
    intro x y hx hy
    change form k (A.firstKind x) = 0 at hx
    change form k (A.firstKind y) = 0 at hy
    change form k (A.firstKind (x*y)) = 0
    rw [A.first_commute (hc _ _),map_add,hx,hy,zero_add]

variable {k : X.I → ℤ}

theorem kernel_axis (hj : k A.j ≠ 0) : A.kernel hc k ⊓ A.axisGroup = ⊥ := by
  apply le_bot_iff.mp
  rintro x ⟨hx,t,rfl⟩
  change form k (A.firstKind (A.Z.z t)) = 0 at hx
  rw [A.first_axis,form_single] at hx
  have he := (mul_eq_zero.mp hx).resolve_left (Int.cast_ne_zero.mpr hj)
  rw [he,A.Z.zero]
  exact Subgroup.one_mem _

theorem kernel_height (hj : k A.j ≠ 0) (hb : 0 < B) (hk : ∀ i, (k i).natAbs ≤ B) :
    PlaneHeight (2*(B*B)) (Set.range fun x : ↥(A.kernel hc k) => A.firstKind x.val) := by
  have he : Set.range (fun x : ↥(A.kernel hc k) => A.firstKind x.val) =
      {v | form k v = 0} := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    intro hv
    have h : A.firstKind.symm v ∈ A.kernel hc k := by
      change form k (A.firstKind (A.firstKind.symm v)) = 0
      rw [Equiv.apply_symm_apply]
      exact hv
    exact ⟨⟨_,h⟩,A.firstKind.apply_symm_apply _⟩
  rw [he]
  exact form_plane hj hb hk

theorem kernel_correction {u v : ℝ} {i : X.I} {x : X.G} (hi : k i ≠ 0)
    (he : form k (A.firstKind x) = u+v) :
    (A.ray i (u/k i))⁻¹ * x * (A.ray i (v/k i))⁻¹ ∈ A.kernel hc k := by
  change form k (A.firstKind _) = 0
  rw [A.first_commute (hc _ _),A.first_commute (hc _ _),A.first_inv,A.first_inv,A.first_ray,
    A.first_ray,map_add,map_add,map_neg,map_neg,form_single,form_single,he,
    mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hi),mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hi)]
  ring

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
