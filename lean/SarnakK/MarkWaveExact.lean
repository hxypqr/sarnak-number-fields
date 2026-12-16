module

public import SarnakK.MarkWaveRealization

/-!
# Compatibility between a chart and its group realization
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev.Realization
open NumberField
open scoped Classical BigOperators

variable {p : Presentation} {M : Realization p}

structure Exact (M : Realization p) : Prop where
  diff : ∀ x y, p.chart.displacement (M.law.coord x) (M.law.coord y) = M.law.coord (x*y⁻¹)
  power : ∀ x i (m : ℤ), M.law.coord (x * M.gen i ^ m) = p.chart.shift i (M.law.coord x) m

theorem Exact.zero (h : M.Exact) : M.law.coord 1 = 0 := by
  simpa only [Chart.displacement,p.chart.self,inv_one,mul_one] using (h.diff 1 1).symm

theorem Exact.right (h : M.Exact) (x y z : M.G) :
    p.chart.displacement (M.law.coord (x*z)) (M.law.coord (y*z)) =
      p.chart.displacement (M.law.coord x) (M.law.coord y) := by
  rw [h.diff,h.diff,mul_inv_rev,← mul_assoc,mul_inv_cancel_right]

theorem axis (M : Realization p) (i : Fin p.dim) (m : ℤ) :
    M.gen i ^ m ∈ M.lattice :=
  M.lattice.zpow_mem (Subgroup.subset_closure (Set.mem_range_self i)) _

end SarnakK.Malcev.Realization
