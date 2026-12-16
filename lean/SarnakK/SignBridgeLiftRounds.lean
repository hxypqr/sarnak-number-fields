module

public import SarnakK.SignBridgeLiftAdaptive

/-!
# Robust lifting from spectral data with an adaptive choice of subgraphs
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

set_option maxHeartbeats 2000000 in
omit [NumberField K] in
theorem Network.adaptive {b e : ℝ} (h : Network G S t) (D : EdgeData μ J G Y P.card C W η)
    (hY : 0 < Y) (hL : 0 < L) (hN : 0 < (P.card:ℝ)) (hcap : (I.card:ℝ) ≤ L)
    (hc : 0 < C) (hs : 0 < σ) (hw : 0 ≤ W)
    (hsmall : (1/Y)*(2*η^2)*W ≤ errorLimit (L/Y*C) (t/2) σ) :
    let t₀ := firstDegree (L/Y*C) (t/2)
    let d := layerDegree (L/Y*C) (t/2) σ
    let β := seedFloor (L/Y*C) (t/2) σ
    0 ≤ e → 8*((1/Y)*(2*η^2)*W) ≤ d → 8*(L/Y*C)*b ≤ d →
    4*e + d*(1/L) ≤ d*b → 4*e ≤ d*(t₀/2) → 16*(e+2*(4*e/d)) ≤ β →
    ∃ U V : Finset ↥S, ∃ Z : ℕ → Finset ↥S, ∃ R : Arcs I P → Finset ↥S,
      (∀ H, R H ⊆ Z 4) ∧ (∀ H H', H' ⊆ H → R H ⊆ R H') ∧
      ∀ H ⊆ G, (∀ a b, (a,b) ∈ H → (b,a) ∈ H) →
      ((G \ H).card:ℝ) ≤ e*L*(P.card:ℝ)^2 →
      d * mass (1/L) (R H) ≤ 4*e ∧
      LiftRegion (1/L) σ (t₀/2) (d/2) (β/2)
        (onSet (labelKernel H (fun a => a.1.val) S L P.card) (Z 4 \ R H))
        (U \ R H) (V \ R H) (fun i => Z i \ R H) ∧
      Network (I := I) (P := P) H ((Z 4 \ R H).image Subtype.val) d := by
  intro t₀ d β he hε hb hgap hsize hβ
  obtain ⟨U,V,Z,hreg⟩ := h.region D hY hL hN hcap hc hs hw hsmall
  obtain ⟨F,hF,hF'⟩ := edge_comparison hY D
  obtain ⟨E,hE,hE'⟩ := labelKernel_majorant G (fun a => a.1.val) S h.subset
    hY hL P.card F hF hF'
  obtain ⟨_,_,hd,ht,_⟩ := degree_thresholds (show 0 < L/Y*C by positivity) (half_pos h.pos) hs
  exact ⟨U,V,Z,h.adaptive_region hL hN hd ht (by positivity) he hε hb hgap hsize hβ
    E hE hE' hreg⟩

end SarnakK.SimLift
