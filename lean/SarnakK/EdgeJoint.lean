module

public import SarnakK.EdgeLocations

/-!
# A single operator estimate and twisted expansion inherited by every subgraph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

open ColourMatrix
variable {I : Type} [Fintype I] {Z P : Finset (𝓞 K)}
    {E : Finset ((↥Z × ↥P) × (↥Z × ↥P))}
    {r A Y N C W e : ℝ}

variable {U : BallSupply K} {Q : ℕ} {D ε L : ℝ}
  {s : R.Smear μ r A} {M : (R.Torus →ₜ* Circle) → ℝ}

open SimLift

def Joint (E : SimLift.Arcs Z P) (Y C W e D : ℝ) : Prop :=
  ∃ Ω I : Type, ∃ _ : MeasurableSpace Ω, ∃ _ : Fintype I,
    ∃ ν : Measure Ω, ∃ T : EdgeData ν I E Y P.card C W e,
    ∀ b : ℕ, 0 < b → (b:ℝ) ≤ D → ∀ H : Subgroup (labelRing K b)ˣ,
      ∃ g : I → (labelRing K b)ˣ ⧸ H,
        (∀ p : ↥P, g (T.embed p) = QuotientGroup.mk' H (labelUnit b p.val)) ∧
        ∀ a : ↥Z → (labelRing K b)ˣ ⧸ H, TwistInput T a g

variable {R μ}

set_option maxHeartbeats 1800000 in
theorem TestBounds.joint (h : R.TestBounds μ U Q s M D L ε e)
    (hp : TestPositions s U Q E Y)
    (hc : (∑' ξ, 2*M ξ^2) ≤ C) (hw : A*(r⁻¹)^dK ≤ W) :
    Joint E Y C W e D := by
  let : MeasurableSpace (R.Torus →ₜ* Circle) := ⊤
  let : DiscreteMeasurableSpace (R.Torus →ₜ* Circle) :=
    ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  let T := h.cover hp
  let F : FourierCover μ ↥(U.T Q) E Y P.card C W e :=
    { T with total := T.total.trans hc, energy := T.energy.trans hw }
  refine ⟨_,_,inferInstance,inferInstance,_,F.data,fun b hb hD => ?_⟩
  refine edge_residue R μ hb F (fun i => i.val) (fun _ => rfl)
    (fun i => (U.bounds _ _ i.property).1) ?_ h.nonneg
    (fun i => (h.atom _ i.property).2) (h.cost b hb hD) (h.test hb hD)
  exact fun p q he => Subtype.ext (U.inj _ p.property q.property he)

theorem Joint.spread {D t : ℝ} (h : Joint E Y C W e D)
    (hY : 0 < Y) (hN : 0 < (P.card:ℝ)) (ht : 0 < t)
    (hsmall : 2*((1/Y)*(2*e^2)*W) ≤ t/4) :
    QuotientSpread E t D (8*C/Y/t) := by
  obtain ⟨Ω,I,_,_,ν,T,hT⟩ := h
  exact quotientSpread_of_edges hY hN ht hsmall T hT

end SarnakK.PrimeTransfer.ArchPeriod
