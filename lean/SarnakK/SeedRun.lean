module

public import SarnakK.SeedGrid
public import SarnakK.RowBridgeRun

/-!
# Launching the full row construction on the initial dictionary
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw Hecke OrdinaryLaw.EntropyGrid OrdinaryLaw.EntropyScale
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {n : ℕ} {Z ε : ℝ} (s : Start e T U n Z ε)
    {A : BallSupply K} {C L : ℕ} {P : Source A} {G : Mesh K C L} {u : ℝ}
    (B : Chain P G u)

def Start.state := (s.cut.seed s.η).state s.W s.b

def Start.side := (radius s.P.D.m)^2

def Start.timeRadius := (radius s.P.D.m:ℝ)*Z

def Start.scales (u : ℝ) :=
  rowScale (e:=e) (R:=T) (U:=U) s.side (theta (Module.finrank ℚ K) u)

set_option maxHeartbeats 1500000 in
theorem Start.run (G₀ : RowGeometry e)
    (hT : Tendsto T (U : Filter ℕ) atTop) (hB : B.first = initial n)
    (hq : 1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η) : ℝ)) ≤
        (normCap K s.P.D.m:ℝ)^3)
    (h : B.Fits s.cut.ceiling s.g G₀.C s.side) :
    ∃ H : EntropyRun s.state (B.plan s.cut.ceiling s.g) (depth u),
      H.Scales (s.scales u) ∧
      ∀ j ≤ depth u, ∀ i, Nonempty
        (RowInvariant B G₀ s.timeRadius s.side j ((H.schedule.history j).state i)) :=
  run_rows (A := s.state) (r₀ := s.timeRadius) (L₀ := s.side) B G₀ h hT s.shape
    s.rate (s.first_budget B hB hq) (fun j _ => s.layer_coprime B hB j)

end SarnakK.Seed
