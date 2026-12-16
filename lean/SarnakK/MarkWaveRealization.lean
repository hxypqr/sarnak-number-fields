module

public import SarnakK.MarkWaveGroup
public import SarnakK.MarkWaveFibreRange
public import SarnakK.HeckeBridgeTransport

/-!
# Reading a graded observable on its right-lattice quotient

The group is not required to have a normal lattice. Invariance is
proved on the generators and extended to the entire generated
subgroup by closure induction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open NumberField PrimeTransfer PrimeTransfer.MarkWave
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {r d : ℕ} {p : Presentation} {b : Letter}

theorem GradedGroup.coordinates {G : Type} [Group G] (M : GradedGroup G r) :
    GradedCoordinates e (M.profile d) M.coord (M.paths e d) := fun _ => M.mem_paths

theorem GradedGroup.hasGrades {G : Type} [Group G] (M : GradedGroup G r) :
    Lifting.Bundle.HasGrades e (M.paths e d) :=
  ⟨r,M.profile d,M.coord,M.coordinates⟩

structure Realization (p : Presentation) where
  G : Type
  [group : Group G]
  law : GradedGroup G p.dim
  gen : Fin p.dim → G
  shift : ∀ g i, law.coord (g * gen i) = p.chart.shift i (law.coord g) 1

attribute [instance] Realization.group

namespace Realization

variable (M : Realization p)

def lattice : Subgroup M.G := Subgroup.closure (Set.range M.gen)

def profile := M.law.profile p.degree

theorem degree_le (i) : p.degree ≤ M.profile i := M.law.ge_degree _ _

def paths (e : Coordinates K) := M.law.paths e p.degree

def point (x : Space p.dim) : M.G ⧸ M.lattice := QuotientGroup.mk (M.law.coord.symm x)

theorem point_coord (g : M.G) : M.point (M.law.coord g) = QuotientGroup.mk g := by
  rw [point,Equiv.symm_apply_apply]

theorem invariant {F : Space p.dim → ℂ} (h : p.chart.Observable p.L F)
    {γ : M.G} (hγ : γ ∈ M.lattice) : ∀ g, F (M.law.coord (g*γ)) = F (M.law.coord g) := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    intro g
    rw [M.shift]
    simpa only [Int.cast_one] using h.period i (M.law.coord g) 1
  | one => exact fun _ => by rw [mul_one]
  | mul x y _ _ hx hy =>
    intro g
    rw [← mul_assoc,hy,hx]
  | inv x _ hx =>
    intro g
    simpa only [inv_mul_cancel_right] using (hx (g*x⁻¹)).symm

def descend {F : Space p.dim → ℂ} (h : p.chart.Observable p.L F) : M.G ⧸ M.lattice → ℂ :=
  Quotient.lift (s := QuotientGroup.leftRel M.lattice) (fun g => F (M.law.coord g)) (by
    intro g k hg
    have he := M.invariant h (QuotientGroup.leftRel_apply.mp hg) g
    simpa only [mul_inv_cancel_left] using he.symm)

theorem descend_mk {F : Space p.dim → ℂ} (h : p.chart.Observable p.L F) (g : M.G) :
    M.descend h (QuotientGroup.mk g) = F (M.law.coord g) := rfl

theorem descend_point {F : Space p.dim → ℂ} (h : p.chart.Observable p.L F) (x : Space p.dim) :
    M.descend h (M.point x) = F x := by
  rw [point,descend_mk,Equiv.apply_symm_apply]

theorem descend_unit {F : Space p.dim → ℂ} (h : p.chart.Observable p.L F)
    (x : M.G ⧸ M.lattice) : ‖M.descend h x‖ ≤ 1 := by
  obtain ⟨g,rfl⟩ := QuotientGroup.mk_surjective x
  exact h.unit _

end Realization
end SarnakK.Malcev
