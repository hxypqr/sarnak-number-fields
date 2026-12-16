module

public import SarnakK.DetectKHyperplane

/-!
# A resonant subgroup avoiding the marked central line
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic
open MeasureTheory AddCircle Vertical
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {M L B r : ℕ} (A : X.CentralData 1 M)


variable {k : X.I → ℤ}

def wall (k : X.I → ℤ) : Subgroup X.G where
  carrier := {x | form k (X.coord x) = 0}
  one_mem' := by change form k (X.coord 1) = 0; rw [A.law.zero,map_zero]
  inv_mem' := by
    intro x hx
    change form k (X.coord x) = 0 at hx
    change form k (X.coord x⁻¹) = 0
    rw [A.linear_inv,map_neg,hx,neg_zero]
  mul_mem' := by
    intro x y hx hy
    change form k (X.coord x) = 0 at hx
    change form k (X.coord y) = 0 at hy
    change form k (X.coord (x*y)) = 0
    rw [A.linear_coord,map_add,hx,hy,zero_add]

theorem wall_trivial (hj : k A.j ≠ 0) (t : ℝ) (h : A.Z.z t ∈ A.wall k) : t = 0 := by
  change form k (X.coord (A.Z.z t)) = 0 at h
  rw [A.axis_single,form_single] at h
  exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hj)

theorem wall_height (hj : k A.j ≠ 0) (hb : 0 < B) (hk : ∀ i, (k i).natAbs ≤ B) :
    PlaneHeight (2*(B*B)) (Set.range fun x : ↥(A.wall k) => X.lieCoord 1 x.val) := by
  have he : Set.range (fun x : ↥(A.wall k) => X.lieCoord 1 x.val) =
      {v | form k v = 0} := by
    ext v
    constructor
    · rintro ⟨x,rfl⟩
      dsimp only
      rw [A.linear_log]
      exact x.property
    intro hv
    have h : X.coord.symm v ∈ A.wall k := by
      change form k (X.coord (X.coord.symm v)) = 0
      rw [Equiv.apply_symm_apply]
      exact hv
    exact ⟨⟨_,h⟩,(A.linear_log _).trans (X.coord.apply_symm_apply _)⟩
  rw [he]
  exact form_plane hj hb hk

theorem axis_path {v : 𝓞 K → ℝ} (hv : ∀ x y, v (x+y) = v x + v y) :
    (fun t => A.Z.z (v t)) ∈ X.paths := by
  apply A.path_of_linear
  intro x y
  rw [hv,A.Z.add]

theorem axis_smooth {v : 𝓞 K → ℝ} (hv : ∀ x y, v (x+y) = v x + v y)
    (hh : ∀ i, |v (timeBasis e i)| ≤ (B:ℝ)/L) :
    X.smoothSteps L B (fun t => A.Z.z (v t)) := by
  intro t _ i _
  dsimp only
  rw [add_comm t,hv,A.Z.add,mul_inv_cancel_right,A.axis_single]
  exact (single_norm _ _).trans (hh _)

end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.CentralData
