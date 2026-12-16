module

public import SarnakK.SeedRun
public import SarnakK.LawEntropyInterval
public import SarnakK.RowBridgePrefixWindows

/-!
# Two consecutive layouts and their actual seed windows
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical BigOperators

open OrdinaryLaw Hecke OrdinaryLaw.EntropyGrid OrdinaryLaw.EntropyScale
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {n : ℕ} {Z ε : ℝ} (s : Start e T U n Z ε)
    {A : BallSupply K} {C L : ℕ} {P : Source A} {G : Mesh K C L} {u : ℝ}
    (B : Chain P G u)

set_option maxHeartbeats 4500000 in
theorem Start.row_layouts (G₀ : RowGeometry e)
    (hT : Tendsto T (U : Filter ℕ) atTop) (hB : B.first = initial n)
    (hq : 1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η) : ℝ)) ≤
        (normCap K s.P.D.m:ℝ)^3)
    (h : B.Fits s.cut.ceiling s.g G₀.C s.side) :
    ∃ H : EntropyRun s.state (B.plan s.cut.ceiling s.g) (depth u),
    ∃ X : EntropyLayout (EntropyHistory.start s.state) (H.schedule.history (early u)),
    ∃ Y : EntropyLayout (H.schedule.history (early u)) (H.schedule.history (depth u)),
      X.Resolves ∧ X.slots = B.block 0 (early u * width u) ∧
      Y.slots = B.block (early u * width u) ((depth u - early u) * width u) ∧
      (∀ j, Nonempty (PrefixWindow e
        ((H.schedule.history (early u)).state (X.baseIndex j)).toEntropyWindow
        G₀.B (radius s.P.D.m) Z ((radius s.P.D.m:ℝ)^2) (X.slots.spanSize j))) ∧
      (∀ j b, Nonempty (PrefixWindow e
        ((H.schedule.history (depth u)).state (Y.suffix.join (X.baseIndex j,Y.index b))).toEntropyWindow
        G₀.B (radius s.P.D.m) Z ((radius s.P.D.m:ℝ)^2)
          (X.slots.spanSize j * Y.slots.spanSize b))) := by
  obtain ⟨H,hs,hi⟩ := s.run B G₀ hT hB hq h
  have hm := early_le_depth B.one
  obtain ⟨X,hX,hx,hb⟩ := hs.prefix (early u) hm
  obtain ⟨Y,_,hy,hc⟩ := hs.interval (early u) (depth u) hm le_rfl
  refine ⟨H,X,Y,hX,hb,hc,?_⟩
  exact row_prefix_windows (T := radius s.P.D.m) (z := Z) (A := s.state)
    h s.shape (by rw [Start.side,Nat.cast_pow]) H hi hm X Y hx hy

end SarnakK.Seed
