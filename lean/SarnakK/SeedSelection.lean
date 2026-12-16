module

public import SarnakK.SeedLaunch
public import SarnakK.LawEntropyReady

/-!
# Simultaneous solvability of all row hypotheses at large orders
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw Hecke OrdinaryLaw.EntropyGrid OrdinaryLaw.EntropyScale

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {T : ℕ → ℝ} {U : Ultrafilter ℕ} {Z ε : ℝ} {A : BallSupply K}

set_option maxHeartbeats 1200000 in
theorem select_run (P : Source A) {C : ℕ} (mesh : ∀ L : ℕ, 0 < L → Nonempty (Mesh K C L))
    (G₀ : RowGeometry e) (hT : Tendsto T (U : Filter ℕ) atTop) (hZ : 1 ≤ Z) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ∃ (G : Mesh K C (meshSize (Module.finrank ℚ K) G₀.C n)) (B : Chain P G n)
        (s : Start e T U n Z ε),
        B.first = initial n ∧ B.Cheap ∧ (n:ℝ) ≤ s.g ∧
        1 + Real.log (2 * (Ideal.absNorm (s.P.D.period s.η) : ℝ)) ≤
          (normCap K s.P.D.m:ℝ)^3 ∧
        B.Fits s.cut.ceiling s.g G₀.C s.side := by
  obtain ⟨α,hα,hstart⟩ := start_parameters P C G₀ hT hZ hε
  filter_upwards [hstart,EntropyGrid.fits P C G₀.large hα] with n hs hfit
  obtain ⟨G⟩ := mesh (meshSize (Module.finrank ℚ K) G₀.C n) (by unfold meshSize; omega)
  obtain ⟨B,s,hB,cheap,hn,hlo,hhi,hM,hM',hp⟩ := hs G
  refine ⟨G,B,s,hB,cheap,hn,hp,?_⟩
  unfold Start.side
  rw [s.P.order]
  exact hfit B hB _ _ hM hM' hlo hhi

end SarnakK.Seed
