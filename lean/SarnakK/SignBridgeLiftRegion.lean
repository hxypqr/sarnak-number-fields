module

public import SarnakK.FrequencyRegion
public import SarnakK.LiftRounds
public import SarnakK.RowSignNetwork

/-!
# A four-layer robust region from a pruned spectral network
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open NumberField Overlap RobustSet Frequency MeasureTheory

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {I P S : Finset (𝓞 K)} {G H : Arcs I P} {L Y C W η σ t : ℝ}
    {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}

omit [NumberField K] in
theorem Network.max_degree (h : Network G S t) (x) (hx : x ∈ S) :
    ((outgoing G (fun a => a.1.val) S x).card:ℝ) ≤ (P.card:ℝ)^2 := by
  rw [← h.row_card x]
  have hs : primeRow G S x ⊆ P ×ˢ P := by
    intro a ha
    obtain ⟨h₁,h₂,_⟩ := h.row_labels x hx a ha
    exact Finset.mem_product.mpr ⟨h₁,h₂⟩
  have hh := Finset.card_le_card hs
  rw [Finset.card_product] at hh
  rw [sq]
  exact_mod_cast hh

set_option maxHeartbeats 650000 in
omit [NumberField K] in
theorem Network.region (h : Network G S t) (D : EdgeData μ J G Y P.card C W η)
    (hY : 0 < Y) (hL : 0 < L) (hN : 0 < (P.card:ℝ)) (hcap : (I.card:ℝ) ≤ L)
    (hc : 0 < C) (hs : 0 < σ) (hw : 0 ≤ W)
    (hsmall : (1/Y)*(2*η^2)*W ≤ errorLimit (L/Y*C) (t/2) σ) :
    ∃ U V : Finset ↥S, ∃ Z : ℕ → Finset ↥S,
      LiftRegion (1/L) σ (firstDegree (L/Y*C) (t/2)) (layerDegree (L/Y*C) (t/2) σ)
        (3/4 * seedFloor (L/Y*C) (t/2) σ)
        (onSet (labelKernel G (fun a => a.1.val) S L P.card) (Z 4)) U V Z := by
  obtain ⟨F,hdom,hF⟩ := edge_comparison hY D
  have hb := choose_cutoff (show 0 < L/Y*C by positivity) (half_pos h.pos) hs (by positivity) hsmall
  refine labelled_region G (fun a => a.1.val) h.symmetric h.subset h.nonempty
    hY hL hN hcap hb ?_ h.max_degree F hdom hF
  intro x hx
  rw [div_mul_eq_mul_div]
  exact h.degree x hx

end SarnakK.SimLift
