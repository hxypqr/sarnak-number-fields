module

public import SarnakK.SeedSelection
public import SarnakK.PrefixBridgeTail
public import SarnakK.PrefixBridgeRecovery

/-!
# Prefix recovery for every number field

The time radius and the geometric constants are fixed before the required
accuracy. For each accuracy take a common index in the eventual ranges
for the predictor, the grid and the final prime observation.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

open OrdinaryLaw.EntropyGrid Seed

variable {K : Type} [Field K] [NumberField K]

set_option maxHeartbeats 2200000 in
theorem prefix_of_balanced_primes {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {P : BallSupply K}
    (L : UpperBox e Ω R U P) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hP : ∀ N, ∀ p ∈ P.T N, ∀ x : Fin (Module.finrank ℚ K) → ℝ,
      ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖) :
    Nonempty (PrefixScheme L) := by
  obtain ⟨G₀⟩ := row_geometry e
  obtain ⟨A⟩ := EntropyGrid.source P
  obtain ⟨C,hC⟩ := meshes K
  let r₀ := max 1 (2*G₀.B*L.B*prefixOuter e*prefixFactor e)
  obtain ⟨c,t,hc,ht,htarget⟩ := prefix_targets L G₀.B G₀.one r₀ (le_max_right _ _)
  apply prefix_scheme_of_budget (L:=L) hc ht hR
  intro N₀ ε hε
  obtain ⟨κ,δ,hκ,hδ,hZ⟩ := htarget N₀ ε hε
  have hrun := select_run A hC G₀ hR (show 1 ≤ r₀ from le_max_left _ _) hδ
  have hstage := prefix_stage_tail (r₀:=r₀) (c:=c) (t:=t) (N₀:=N₀) (ε:=ε) L A C G₀ hκ hδ
  obtain ⟨n,⟨Z⟩,⟨G,B,s,hB,_,hg,hq,hfit⟩,hstep⟩ :=
    (hZ.and (hrun.and hstage)).exists
  exact hstep B s Z hR hP hB hg hq hfit

theorem prefix_recovery (K : Type) [Field K] [NumberField K] : PrefixRecovery K := by
  intro e Ω _ _ R hR U hu
  obtain ⟨G,hG,h⟩ := prefix_top_balance e
  exact ⟨G,hG,fun P hp L _ _ _ _ => prefix_of_balanced_primes L (hR.mono_left hu) (h P hp)⟩

end SarnakK.Hecke
