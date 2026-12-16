module

public import SarnakK.RowBridgeRun
public import SarnakK.PrefixBridgeShape
public import SarnakK.LawEntropyAligned

/-!
# Exact scales and window bounds at the two ends of the suffix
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
variable {T m : ℕ} {z : ℝ}

def RowInvariant.toPrefix (s : RowInvariant B G ((T:ℝ)*z) L₀ j A)
    (F : B.Fits M g G.C L₀) (hz : 0 < (T:ℝ)*z)
    (hL : (L₀:ℝ) = (T:ℝ)^2) (hj : j ≤ depth u) {Y : ℝ}
    (he : rowScale L₀ θ j A = Y) :
    PrefixWindow e A.toEntropyWindow G.B T z ((T:ℝ)^2) Y where
  a := s.window.a
  r := s.window.r
  L := s.window.L
  shape := s.window.shape
  balanced := s.window.balanced
  radius := by rw [s.radius]; exact row_radius B.one hj hz.le
  width := by rw [← hL]; exact s.sides F hj
  norm := s.scale.symm.trans he

set_option maxHeartbeats 3500000 in
theorem row_prefix_windows (F : B.Fits M g G.C L₀)
    (h₀ : WindowShape e A.toEntropyWindow 1 ((T:ℝ)*z) L₀)
    (hL : (L₀:ℝ) = (T:ℝ)^2) (H : EntropyRun A (B.plan M g) (depth u))
    (hi : ∀ j ≤ depth u, ∀ i, Nonempty
      (RowInvariant B G ((T:ℝ)*z) L₀ j ((H.schedule.history j).state i)))
    (hm : m ≤ depth u)
    (X : EntropyLayout (EntropyHistory.start A) (H.schedule.history m))
    (Y : EntropyLayout (H.schedule.history m) (H.schedule.history (depth u)))
    (hX : X.Scales (rowScale L₀ θ 0) (rowScale L₀ θ m))
    (hY : Y.Scales (rowScale L₀ θ m) (rowScale L₀ θ (depth u))) :
    (∀ j, Nonempty (PrefixWindow e
      ((H.schedule.history m).state (X.baseIndex j)).toEntropyWindow
      G.B T z ((T:ℝ)^2) (X.slots.spanSize j))) ∧
    (∀ j b, Nonempty (PrefixWindow e
      ((H.schedule.history (depth u)).state (Y.suffix.join (X.baseIndex j,Y.index b))).toEntropyWindow
      G.B T z ((T:ℝ)^2) (X.slots.spanSize j * Y.slots.spanSize b))) := by
  have hx (j : X.slots.Tuple) :
      rowScale L₀ θ m ((H.schedule.history m).state (X.baseIndex j)) = X.slots.spanSize j := by
    refine (hX () j).trans ?_
    change rowScale L₀ θ 0 A * X.slots.spanSize j = _
    rw [initial_rowScale h₀,one_mul]
  refine ⟨fun j => ⟨(hi m hm _).some.toPrefix F h₀.positive hL hm (hx j)⟩,fun j b => ?_⟩
  exact ⟨(hi _ le_rfl _).some.toPrefix F h₀.positive hL le_rfl
    ((hY (X.baseIndex j) b).trans (congrArg (· * Y.slots.spanSize b) (hx j)))⟩

end SarnakK.OrdinaryLaw
