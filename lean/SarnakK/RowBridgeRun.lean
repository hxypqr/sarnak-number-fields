module

public import SarnakK.RowBridgeStep
public import SarnakK.LawEntropyScales

/-!
# The full entropy run with real windows and a multiplicative scale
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

theorem initial_rowScale (h₀ : WindowShape e A.toEntropyWindow 1 r₀ L₀) :
    rowScale L₀ θ 0 A = 1 := by
  rw [rowScale,rowSide,h₀.card,Ideal.span_singleton_one,Ideal.absNorm_top]
  push_cast
  rw [one_mul,div_self (by positivity)]

set_option maxHeartbeats 3500000 in
theorem run_rows (B : Chain P W u) (G : RowGeometry e) (F : B.Fits M g G.C L₀)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (h₀ : WindowShape e A.toEntropyWindow 1 r₀ L₀) (hinit : A.Rate M g)
    (hq : 1 + Real.log (2 * (Ideal.absNorm A.q : ℝ)) ≤ B.bill 0)
    (hseed : ∀ j < depth u, ∀ l, IsCoprime A.q ((B.layer j).ideals l)) :
    ∃ H : EntropyRun A (B.plan M g) (depth u), H.Scales (rowScale L₀ θ) ∧
      ∀ j ≤ depth u, ∀ i, Nonempty
        (RowInvariant B G r₀ L₀ j ((H.schedule.history j).state i)) := by
  let H : EntropyRun A (B.plan M g) (depth u) := {
    P := fun j Q => Nonempty (RowInvariant B G r₀ L₀ j Q)
    init := ⟨RowInvariant.initial G h₀ hq hseed⟩
    initial := hinit
    step := fun j hj Q s h =>
      ⟨(s.some.step F hj h hR).choose,fun b => ((s.some.step F hj h hR).choose_spec b).1⟩ }
  refine ⟨H,?_,fun _ hj i => H.invariant hj i⟩
  intro j hj i b
  have hs : Nonempty (RowInvariant B G r₀ L₀ j ((H.schedule.history j).state i)) :=
    H.invariant hj.le i
  exact ((hs.some.step F hj (H.rate hj.le i) hR).choose_spec b).2

end SarnakK.OrdinaryLaw
