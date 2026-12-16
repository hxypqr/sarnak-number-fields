module

public import SarnakK.MarkWaveExact

/-!
# The maximal right invariant pseudometric below a coordinate cost

The dual formula takes a supremum over real scalar tests. It requires
neither a triangle inequality for the original coordinate cost nor a
choice of nearly minimizing chains.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open scoped Classical BigOperators

structure Gauge (G : Type) [Group G] where
  size : G → ℝ
  nonneg : ∀ g, 0 ≤ size g

namespace Gauge

variable {G : Type} [Group G] (A : Gauge G)

def Tests := {f : G → ℝ // ∀ x y, |f x - f y| ≤ A.size (x*y⁻¹)}

instance : Nonempty A.Tests := ⟨⟨fun _ => 0,fun x y => by simpa using A.nonneg (x*y⁻¹)⟩⟩

def δ (x y : G) : ℝ := ⨆ f : A.Tests, |f.val x - f.val y|

theorem le_delta (f : A.Tests) (x y : G) : |f.val x - f.val y| ≤ A.δ x y := by
  refine le_ciSup (f := fun a : A.Tests => |a.val x - a.val y|) ?_ f
  exact ⟨A.size (x*y⁻¹),by rintro _ ⟨g,rfl⟩; exact g.property x y⟩

theorem delta_le (x y : G) : A.δ x y ≤ A.size (x*y⁻¹) :=
  ciSup_le (fun f => f.property x y)

theorem delta_self (x : G) : A.δ x x = 0 := by simp [δ]

theorem delta_comm (x y : G) : A.δ x y = A.δ y x := by
  apply iSup_congr
  exact fun f => abs_sub_comm _ _

theorem delta_triangle (x y z : G) : A.δ x z ≤ A.δ x y + A.δ y z := by
  refine ciSup_le fun f => ?_
  exact (abs_sub_le _ (f.val y) _).trans (add_le_add (A.le_delta f x y) (A.le_delta f y z))

theorem right_le (x y z : G) : A.δ (x*z) (y*z) ≤ A.δ x y := by
  refine ciSup_le fun f => ?_
  refine A.le_delta ⟨fun t => f.val (t*z),?_⟩ x y
  intro a b
  simpa only [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] using f.property (a*z) (b*z)

theorem right (x y z : G) : A.δ (x*z) (y*z) = A.δ x y := by
  refine le_antisymm (A.right_le x y z) ?_
  simpa only [mul_inv_cancel_right] using A.right_le (x*z) (y*z) z⁻¹

@[instance_reducible] def metric : PseudoMetricSpace G where
  dist := A.δ
  dist_self := A.delta_self
  dist_comm := A.delta_comm
  dist_triangle := A.delta_triangle

theorem isometric : let _ := A.metric; IsIsometricSMul Gᵐᵒᵖ G := by
  let _ := A.metric
  exact ⟨fun z => Isometry.of_dist_eq fun x y => A.right x y z.unop⟩

theorem maximal {X : Type} [PseudoMetricSpace X] {f : G → X} {L : ℝ}
    (hL : 0 < L) (h : ∀ x y, dist (f x) (f y) ≤ L * A.size (x*y⁻¹)) (x y : G) :
    dist (f x) (f y) ≤ L * A.δ x y := by
  let t : A.Tests := ⟨fun g => dist (f g) (f y) / L,by
    intro a b
    rw [← sub_div,abs_div,abs_of_pos hL,div_le_iff₀ hL,mul_comm]
    exact (abs_dist_sub_le _ _ _).trans (h a b)⟩
  have he := A.le_delta t x y
  change |dist (f x) (f y) / L - dist (f y) (f y) / L| ≤ _ at he
  rwa [dist_self,zero_div,sub_zero,abs_of_nonneg (div_nonneg dist_nonneg hL.le),
    div_le_iff₀ hL,mul_comm] at he

end Gauge
end SarnakK.Malcev
