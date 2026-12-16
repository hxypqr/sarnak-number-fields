module

public import SarnakK.SignBridgeFlatDescent

/-!
# Flattening a vector-valued family of functions with controlled top derivative
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {Ω V J I ι : Type} [MeasurableSpace Ω] [Fintype I] [Fintype ι]
    {A : Finset V} {μ : Measure Ω}
    {G H : Finset ((↥A × J) × (↥A × J))} {Y N C W e K ρ L : ℝ}

variable {κ : Type} [Fintype κ] {M S η : ℝ} {d n : ℕ}
    {P : ↥A → Jet ι κ} {Δ : ((↥A × J) × (↥A × J)) → ι → ℝ}

def finalDensity (ι κ : Type) [Fintype ι] [Fintype κ] (d : ℕ) (C L ρ : ℝ) :=
  density C L (cap ι κ d) ρ (d+1)

theorem finalDensity_pos (ι κ : Type) [Fintype ι] [Fintype κ] (d : ℕ)
    (hc : 0 < C) (hL : 0 < L) (hr : 0 < ρ) :
    0 < finalDensity ι κ d C L ρ :=
  density_pos hc hL (by unfold cap; positivity) hr _

/-- The common vector controls every endpoint on the whole K-ball, and
every derivative of positive order through d+1 is bounded there. -/
theorem flatten (hY : 0 < Y) (D : EdgeData μ I G Y N C W e)
    (hc : 0 < C) (hL : 0 < L) (hA : (A.card:ℝ) ≤ L*Y) (hN : 0 < N)
    (hs : H ⊆ G) (hr : 0 < ρ) (hh : ρ*Y*N^2 ≤ (H.card:ℝ))
    (he : (1/Y)*(2*e^2)*W ≤ finalDensity ι κ d C L ρ/(4*cap ι κ d*L))
    (hS : 0 ≤ S) (hδ : NoSlope G Δ Y N (finalDensity ι κ d C L ρ) S)
    (hk : 1 ≤ K) (hm : 0 ≤ M) (hp : ∀ x, Along (P x) d)
    (ht : Matches H Δ P d K) (hv : Ends H fun x => Level (P x) (d+1) K M) :
    ∃ E ⊆ H, finalDensity ι κ d C L ρ*Y*N^2 ≤ (E.card:ℝ) ∧
      ∃ a, Ends E fun x => Flat (P x) d K (cost ι K S M d) a :=
  descent hY D hc hL hA hN (by unfold cap; positivity : 0 < cap ι κ d) (fun _ => cap_le ι κ)
    hs hr hh he hS hδ hk hm hp ht hv

end SarnakK.Flatten
