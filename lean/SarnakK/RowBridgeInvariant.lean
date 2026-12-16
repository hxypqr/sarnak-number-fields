module

public import SarnakK.RowBridgeSide
public import SarnakK.RowBridgePeriodStep

/-!
# An invariant for all histories at one depth of the grid
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

open Hecke PrimeTransfer EntropyGrid
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {G : RowGeometry e} {A : EntropyState e R U}
    {Z : BallSupply K} {C L : ℕ} {P : Source Z} {W : Mesh K C L}
local notation "dK" => Module.finrank ℚ K
open EntropyScale
variable {u M g r₀ : ℝ} {B : Chain P W u} {L₀ : ℕ} {j : ℕ}
local notation "θ" => theta dK u

structure RowInvariant (B : Chain P W u) (G : RowGeometry e) (r₀ : ℝ) (L₀ j : ℕ)
    (A : EntropyState e R U) where
  window : BalancedWindow G A.toEntropyWindow
  radius : window.r = r₀ / θ^j
  side : window.L = rowSide L₀ θ j
  size : window.scale ∈ Set.Icc (B.lo j) (B.hi j)
  period : 1 + Real.log (2 * (Ideal.absNorm A.q : ℝ)) ≤ B.bill j
  fresh : ∀ k, j ≤ k → k < depth u → ∀ l, IsCoprime A.q ((B.layer k).ideals l)

def RowInvariant.initial (G : RowGeometry e) (h₀ : WindowShape e A.toEntropyWindow 1 r₀ L₀)
    (hq : 1 + Real.log (2 * (Ideal.absNorm A.q : ℝ)) ≤ B.bill 0)
    (hseed : ∀ j < depth u, ∀ l, IsCoprime A.q ((B.layer j).ideals l)) :
    RowInvariant B G r₀ L₀ 0 A where
  window := BalancedWindow.initial G h₀
  radius := by simp [BalancedWindow.initial]
  side := rfl
  size := by
    simp [BalancedWindow.initial,BalancedWindow.scale,Chain.lo,Chain.hi,
      Ideal.span_singleton_one,Ideal.absNorm_top,scale]
  period := hq
  fresh k _ := hseed k

variable (s : RowInvariant B G r₀ L₀ j A) (F : B.Fits M g G.C L₀)

theorem RowInvariant.scale : rowScale L₀ θ j A = s.window.scale :=
  rowScale_of_side s.window s.side

include s F

theorem RowInvariant.sides (hj : j ≤ depth u) :
    (s.window.L:ℝ) ∈ Set.Icc ((L₀:ℝ)/2) L₀ := s.side.symm ▸ row_sides F hj

theorem RowInvariant.counts (hj : j ≤ depth u) :
    (Fintype.card A.V : ℝ) ∈ Set.Icc (B.lo j * (L₀:ℝ)^dK)
      (B.hi j * (2*(L₀:ℝ)+1)^dK) := by
  obtain ⟨h₁,h₂⟩ := s.sides F hj
  rw [s.window.count]
  exact ⟨mul_le_mul s.size.1 (pow_le_pow_left₀ (by positivity) (by linarith) _)
    (by positivity) s.window.scale_pos.le,
    mul_le_mul s.size.2 (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (by positivity) (s.window.scale_pos.le.trans s.size.2)⟩

theorem RowInvariant.separate (hj : j < depth u) (a t) :
    G.C * (Fintype.card A.V : ℝ) < (B.layer j).x a t :=
  (mul_le_mul_of_nonneg_left (s.counts F hj.le).2
    ((by norm_num : (0:ℝ) ≤ 2).trans G.large)).trans_lt (F.separate j hj a t)

theorem RowInvariant.length (hj : j < depth u) :
    8*(G.C+3) ≤ (s.window.L:ℝ) * (θ - 1) :=
  F.width.trans (mul_le_mul_of_nonneg_right (s.sides F hj.le).1
    (sub_nonneg.mpr (theta_gt dK B.one).le))

end SarnakK.OrdinaryLaw
