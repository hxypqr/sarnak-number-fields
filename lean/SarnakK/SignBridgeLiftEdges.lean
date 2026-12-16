module

public import SarnakK.SignBridgeLiftActual

/-!
# One-step choice from the initial spectral comparison
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

open NumberField Overlap RobustSet Frequency MeasureTheory

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

variable {e : Coordinates K} {I P S : Finset (𝓞 K)} {G H G₀ : Arcs I P}
    {k r b : ℕ} {A : Stage e r} {Q C₀ T : ℝ} {D : Ladder A.law.scale T k}
    {σ t₀ t β L ε δ C : ℝ} {marks : 𝓞 K → Finset ℕ}

variable {U V : Finset ↥S} {Z : ℕ → Finset ↥S} {Y W η t' : ℝ}
    {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}

set_option maxHeartbeats 1500000 in
theorem FrameSetup.choose_of_edges
    (s : FrameSetup A (inside G ((Z 4).image Subtype.val)) D Q C₀)
    (h : Toll P.card (occupancy dK C₀ (D.cost 51)) (frameCount dK r D C₀)
      (shiftCost r (D.cost 0) (D.deg 0)) b dK σ t₀ t β (L/Y*C) ((1/Y)*(2*η^2)*W) δ)
    (hX : ∀ x ∈ S, (marks x).card ≤ b) (hL : 0 < L) (hcap : (I.card:ℝ) ≤ L)
    (hr : LiftRegion (1/L) σ t₀ t β
      (onSet (labelKernel G (fun a => a.1.val) S L P.card) (Z 4)) U V Z)
    (hY : 0 < Y) (network : Network G₀ S t')
    (data : EdgeData μ J G₀ Y P.card C W η) (hsub : G ⊆ G₀) :
    ∃ H : Arcs I P, Symmetric H ∧
      ((inside G ((Z 4).image Subtype.val) \ H).card:ℝ) ≤ δ*L*(P.card:ℝ)^2 ∧
      ∃ c B, LiftChoice A (inside G ((Z 4).image Subtype.val)) H marks c B
        (D.cost 51) (D.deg 51) := by
  obtain ⟨F,hF,hF'⟩ := edge_comparison hY data
  obtain ⟨E,hE,hE'⟩ := labelKernel_majorant G₀ (fun a => a.1.val) S network.subset
    hY hL P.card F hF hF'
  exact s.choose h network.subset hX hL hcap E
    (fun x y => (kernel_mono projected S hsub hL P.card x y).trans (hE x y)) hE' hr

set_option maxHeartbeats 1500000 in
theorem FrameSetup.choose_of_active {B : Finset (𝓞 K)}
    (s : FrameSetup A (inside G B) D Q C₀)
    (h : Toll P.card (occupancy dK C₀ (D.cost 51)) (frameCount dK r D C₀)
      (shiftCost r (D.cost 0) (D.deg 0)) b dK σ (firstDegree (L/Y*C) (t/2)/2)
      (layerDegree (L/Y*C) (t/2) σ/2) (seedFloor (L/Y*C) (t/2) σ/2)
      (L/Y*C) ((1/Y)*(2*η^2)*W) δ)
    (hX : ∀ x ∈ S, (marks x).card ≤ b) (hL : 0 < L) (hcap : (I.card:ℝ) ≤ L)
    (hr : Active S G B L (L/Y*C) t σ)
    (hY : 0 < Y) (network : Network G₀ S t)
    (data : EdgeData μ J G₀ Y P.card C W η) (hsub : G ⊆ G₀) :
    ∃ H : Arcs I P, Symmetric H ∧ ((inside G B \ H).card:ℝ) ≤ δ*L*(P.card:ℝ)^2 ∧
      ∃ c F, LiftChoice A (inside G B) H marks c F (D.cost 51) (D.deg 51) := by
  obtain ⟨U,V,Z,rfl,hreg⟩ := hr
  exact s.choose_of_edges h hX hL hcap hreg hY network data hsub

end SarnakK.SimLift
