module

public import SarnakK.RealizeKPairClass

/-!
# Extracting fixed graph data for the edge selection
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev NumberField Lifting OrdinaryLaw GraphLie
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {p : Presentation} {M : Realization p} {s D b L : ℕ} {h : NilSize M s D}
    {g : 𝓞 K → M.G × M.G}

def FixedGraph (e : Coordinates K) (_h : NilSize M s D) (b L : ℕ)
    (g : 𝓞 K → M.G × M.G) (φ : M.G ≃* M.G) (Q : ℕ) : Prop :=
  ∃ ε f γ : 𝓞 K → M.G × M.G,
    ε ∈ (square e M s).paths ∧ f ∈ (square e M s).paths ∧ γ ∈ (square e M s).paths ∧
    ‖(square e M s).coord (ε 0)‖ ≤ 1 ∧ f 0 = 1 ∧ γ 0 ∈ M.lattice.prod M.lattice ∧
    (square e M s).smoothSteps L (D^b) ε ∧ RationalPath (square e M s).coord Q γ ∧
    (∀ t, φ (f t).2 = (f t).1) ∧ (∀ t, g t = ε t * f t * γ t) ∧
    ∀ t, (g t).1 = (ε t).1 * φ (ε t).2⁻¹ * φ (g t).2 * (φ (γ t).2⁻¹ * (γ t).1)

theorem CodedGraph.fixed (hg : CodedGraph e h b L g) :
    ∃ (c : GraphCode (Fin p.dim) (D^graphPower p.dim b)) (φ : M.G ≃* M.G) (Q : ℕ),
      Implements h φ (decode c) ∧ 0 < Q ∧ Q ≤ D^b ∧ FixedGraph e h b L g φ Q := by
  obtain ⟨c,φ,hi,_,ε,f,γ,hε,hf,hγ,h₁,h₂,h₃,h₄,⟨Q,hq,hq',hr⟩,h₅,h₆,h₇⟩ := hg
  exact ⟨c,φ,Q,hi,hq,hq',ε,f,γ,hε,hf,hγ,h₁,h₂,h₃,h₄,hr,h₅,h₆,h₇⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
