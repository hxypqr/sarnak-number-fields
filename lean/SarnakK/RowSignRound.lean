module

public import SarnakK.SignBridgeLiftRounds
public import SarnakK.RowSignIterate

/-!
# Relative deletion budgets and the sequence of surviving cores
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

open Overlap RobustSet Frequency MeasureTheory

variable {K : Type} [Field K] [NumberField K]
    {I P S : Finset (𝓞 K)} {G H : Arcs I P} {L Y C W η σ t δ : ℝ} {n : ℕ}
    {Ω J : Type} [MeasurableSpace Ω] [Fintype J] {μ : Measure Ω}

/-- The error rate is charged per round against the same ambient volume L.
The reporting degree is twice the degree used by single-round transport. -/
structure RoundBudget (L C ε t σ δ : ℝ) (n : ℕ) : Prop where
  seeds : 0 < σ
  rate : 0 ≤ δ
  small : ε ≤ errorLimit C (t/2) σ
  noise : 8*ε ≤ layerDegree C (t/2) σ
  gap : ∃ b : ℝ, 8*C*b ≤ layerDegree C (t/2) σ ∧
    4*((n:ℝ)*δ) + layerDegree C (t/2) σ*(1/L) ≤ layerDegree C (t/2) σ*b
  size : 4*((n:ℝ)*δ) ≤ layerDegree C (t/2) σ*(firstDegree C (t/2)/2)
  floor : 16*((n:ℝ)*δ + 2*(4*((n:ℝ)*δ)/layerDegree C (t/2) σ)) ≤ seedFloor C (t/2) σ

def Active (S : Finset (𝓞 K)) (G : Arcs I P) (X : Finset (𝓞 K))
    (L C t σ : ℝ) : Prop :=
  ∃ U V : Finset ↥S, ∃ Z : ℕ → Finset ↥S,
    X = (Z 4).image Subtype.val ∧
    LiftRegion (1/L) σ (firstDegree C (t/2)/2) (layerDegree C (t/2) σ/2)
      (seedFloor C (t/2) σ/2)
      (onSet (labelKernel G (fun a => a.1.val) S L P.card) (Z 4)) U V Z

omit [NumberField K] in
theorem Active.subset {X : Finset (𝓞 K)} (h : Active S G X L C t σ) : X ⊆ S := by
  obtain ⟨_,_,Z,rfl,_⟩ := h
  intro x hx
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
  exact i.property

set_option maxHeartbeats 1800000 in
omit [NumberField K] in
theorem Network.prepare (h : Network G S t) (D : EdgeData μ J G Y P.card C W η)
    (hY : 0 < Y) (hL : 0 < L) (hN : 0 < (P.card:ℝ)) (hcap : (I.card:ℝ) ≤ L)
    (hc : 0 < C) (hw : 0 ≤ W)
    (hr : RoundBudget L (L/Y*C) ((1/Y)*(2*η^2)*W) t σ δ n) :
    ∃ core : Arcs I P → Finset (𝓞 K), (∀ F H, H ⊆ F → core H ⊆ core F) ∧
      ∀ H ⊆ G, Symmetric H → ((G \ H).card:ℝ) ≤ (n:ℝ)*(δ*L*(P.card:ℝ)^2) →
        Active S H (core H) L (L/Y*C) t σ ∧
        Network H (core H) (layerDegree (L/Y*C) (t/2) σ) := by
  obtain ⟨b,hb,hgap⟩ := hr.gap
  obtain ⟨U,V,Z,R,_,hmono,hreg⟩ :=
    h.adaptive D hY hL hN hcap hc hr.seeds hw hr.small
      (mul_nonneg (Nat.cast_nonneg n) hr.rate) hr.noise hb hgap hr.size hr.floor
  refine ⟨fun H => (Z 4 \ R H).image Subtype.val,?_,?_⟩
  · intro F H hs
    apply Finset.image_mono
    intro x hx
    obtain ⟨hz,hn⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hz,fun he => hn (hmono F H hs he)⟩
  intro H hs ha hcost
  rw [← mul_assoc,← mul_assoc] at hcost
  obtain ⟨_,hl,hN'⟩ := hreg H hs ha hcost
  exact ⟨⟨U \ R H,V \ R H,fun i => Z i \ R H,rfl,hl⟩,hN'⟩

end SarnakK.SimLift
