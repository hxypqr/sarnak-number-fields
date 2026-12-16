module

public import SarnakK.KaiKBoxModel

/-!
# Raw comparison books for all orientations of a selected graph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw PrimeTransfer Filter MvPolynomial Horizontal

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

local notation "J" => Fin dK
local notation "V" => (Fin dK → ℝ)

open SimLift MixedCentral Overlap Flatten ArchPeriod Hecke

/-- A common step and denominator on the oriented subgraph yield a raw
comparison in both directions. The unscaled approximation bound does not
grow when returning to the original windows. -/
theorem raw_book_of_cubes (e : Coordinates K) :
    ∀ᶠ D : ℕ in atTop, ∀ {A : BallSupply K} {r : ℕ} {L : SkewLaw r}
      {v Q l d s N : ℕ} {Z : Finset G} {E : Arcs Z (A.T Q)}
      {f : ↥Z → V → (Fin r → ℝ) × ℝ} {B : ℝ} (hv : 0 < v),
      0 < Q → 0 < d → 0 < l → (v:ℝ)/Q ≤ (D:ℝ)^11*l →
      (∀ a ∈ E, ∃ m : G, a.1.2.val*m-a.1.1.val ∈ cube e v ∧
        CubeComparison e L (f a.1.1) (f a.2.1) a.1.2.val a.2.2.val m d l D s N B) →
      RawBook (vertexStage e L s v hv f) E s (d^s*N) B := by
  filter_upwards [restore_window e] with D h
  intro A r L v Q l d s N Z E f B hv hQ hd hl hv' he a ha
  obtain ⟨m,hm,hc⟩ := he a ha
  obtain ⟨ε,γ,hcmp,hsmall,hint⟩ := h (A := A) hQ a.1.2.property hd hl hv' hm hc
  refine ⟨ε,γ,?_,hsmall,hint⟩
  rw [vertexStage_site, vertexStage_site]
  exact hcmp

/-- Passing to the induced network simultaneously preserves all
comparisons, the local model and the density parameter. -/
theorem raw_restrict {e : Coordinates K} {r v s N : ℕ} {L : SkewLaw r}
    {Z T S : Finset G} {E : Arcs Z T} {f : ↥Z → V → (Fin r → ℝ) × ℝ}
    {B η : ℝ} {hv : 0 < v} (h : Network E S η)
    (hf : ∀ z, PolyPair s (f z))
    (hb : RawBook (vertexStage e L s v hv f) E s N B) :
    ∃ F ⊆ E, Network F S η ∧ Ends F (fun z => z.val ∈ S) ∧
      RawBook (vertexStage e L s v hv f) F s N B ∧
      ∃ z H, Model (vertexStage e L s v hv f) S z H := by
  obtain ⟨F,hF,hn,he⟩ := network_endpoints h
  refine ⟨F,hF,hn,he,fun a ha => hb a (hF ha),model_of_polyPair ?_⟩
  intro x hx
  let z : ↥Z := ⟨x,h.subset hx⟩
  change PolyPair s ((vertexStage e L s v hv f).g z.val)
  rw [vertexStage_site]
  exact hf z

end SarnakK.PrimeTransfer.MarkGraph
