module

public import SarnakK.SignBridgeFlatCounts
public import SarnakK.SignBridgeFlatDensity

/-!
# Extracting a common value on a significant family of edges
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

variable {Ω V J I ι : Type} [MeasurableSpace Ω] [Fintype I] [Fintype ι]
    {A : Finset V} {μ : Measure Ω}
    {G H : Finset ((↥A × J) × (↥A × J))} {Y N C W e K ρ L : ℝ}

set_option maxHeartbeats 900000 in
theorem choose (hY : 0 < Y) (D : EdgeData μ I G Y N C W e) (hs : H ⊆ G)
    (a : ↥A → ι → ℝ) (hK : 0 < K) (hd : ∀ g ∈ H, ‖a g.1.1 - a g.2.1‖ ≤ K)
    (hc : 0 < C) (hL : 0 < L) (hA : (A.card:ℝ) ≤ L*Y)
    (hr : 0 < ρ) (hh : ρ*Y*N^2 ≤ (H.card:ℝ)) (hN : 0 < N)
    (he : (1/Y)*(2*e^2)*W ≤ ρ/(4*overlap ι*L)) :
    ∃ c : ι → ℝ, ∃ E ⊆ H, ρ^2/(8*C*(overlap ι*L)^2)*Y*N^2 ≤ (E.card:ℝ) ∧
      ∀ g ∈ E, ‖a g.1.1 - c‖ ≤ 2*K ∧ ‖a g.2.1 - c‖ ≤ 2*K := by
  let S := Finset.univ.image (cell K ∘ a)
  have hm : 0 < overlap ι := by unfold overlap; positivity
  obtain ⟨p,_,hp⟩ := extract S (fun p => ((box a K p).card:ℝ))
    (fun p => ((internal H a K p).card:ℝ)) hY hN hr hm hL
    (hh.trans (internal_sum a hK hd))
    ((box_sum a hK S).trans (mul_le_mul_of_nonneg_left hA hm.le))
  refine ⟨centre K p,internal H a K p,Finset.filter_subset _ _,?_,?_⟩
  · exact concentrated hY hN hr hm hL hc (Nat.cast_nonneg _) he hp (edge_box hY D hs _)
  exact fun g hg => ((internal_mem a K p g).mp hg).2

end SarnakK.Flatten
