module

public import SarnakK.MarkWaveCoordinateLaws
public import SarnakK.MarkWaveTagged

/-!
# Arithmetic and metric control for a rational flag

The lattice contains the coordinate multiples of a common integer
and is contained in the grid with that denominator. The metric is
compared to coordinates only locally in the reverse direction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting
open NumberField Malcev
open scoped Classical BigOperators

variable {I J : Type} {G H B : Type} [Group G] [Group H] [Group B]
    {s d k m : ℕ} {X : G → I → ℝ} {Y : H → J → ℝ}
    {Γ : Subgroup G} {Λ : Subgroup H}

structure LatticeBound (X : G → I → ℝ) (Γ : Subgroup G) (m : ℕ) : Prop where
  denominator : ∀ x ∈ Γ, ∀ i, ∃ n : ℤ, (m:ℝ) * X x i = n
  multiples : ∀ x, (∀ i, ∃ n : ℤ, X x i = (m:ℝ) * n) → x ∈ Γ

theorem LatticeBound.project (h : LatticeBound Y Λ m) (π : CentralMap Λ Γ)
    {f : I → J} (he : ∀ x i, Y x (f i) = X (π.π x) i)
    (lift : ∀ x, ∃ a, π.π a = x ∧ ∀ j, j ∉ Set.range f → Y a j = 0) :
    LatticeBound X Γ m := by
  refine ⟨?_,?_⟩
  · intro x hx i
    obtain ⟨a,ha,rfl⟩ := π.lifts x hx
    rw [← he]
    exact h.denominator a ha _
  intro x hx
  obtain ⟨a,rfl,ha⟩ := lift x
  apply π.maps
  apply h.multiples
  intro j
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [he]
    exact hx i
  exact ⟨0,by rw [ha j hj,Int.cast_zero,mul_zero]⟩

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    [PseudoMetricSpace G] {S : Bundle K G B}

namespace Bundle

structure Flag.Arithmetic (F : Flag e S d k s) : Prop where
  pos : 0 < k
  degree_pos : ∀ i, 0 < F.space.degree i
  law : CoordinateLaws s k F.space.coord
  lattice : ∃ m ≤ k, 0 < m ∧ LatticeBound F.space.coord S.Γ m
  reps : ∀ x : G, ∃ a : G, ∃ z ∈ S.Γ, x = a*z ∧ ‖F.space.coord a‖ ≤ k
  diameter : ∀ x y : G, dist x y ≤ 1
  size : ∀ x : G, dist 1 x ≤ k * ‖F.space.coord x‖
  lower : ∀ x : G, min 1 ‖F.space.coord x‖ ≤ MarkWave.conjugateCost k s k * dist 1 x

def RationalFlag (e : Coordinates K) (s : ℕ) : Tag e s := fun F _ => F.Arithmetic

end Bundle
end SarnakK.PrimeTransfer.MarkWave.Lifting
