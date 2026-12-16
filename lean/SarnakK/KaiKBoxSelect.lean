module

public import SarnakK.KaiKBoxCode
public import SarnakK.RealizeKPairFixed
public import SarnakK.PhaseKColour

/-!
# One graph automorphism, step and rational denominator on a dense network
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical
open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "G" => 𝓞 K

open Malcev MarkWave MarkWave.Lifting MarkWave.NilPair GraphLie SimLift

def graphColourPower (r b : ℕ) := menuPower r b + (2+b)

/-- Keep the inverse height certificate as well as the forward code. -/
def EffectiveCode {P : Presentation} {M : Realization P} {s D B : ℕ}
    (hM : NilSize M s D) (z : GraphCode (Fin P.dim) B) (φ : M.G ≃* M.G) : Prop :=
  Implements hM φ (decode z) ∧ ∃ W, HasHeight W B ∧ Implements hM φ.symm W

theorem fixed_with_height {e : Coordinates K}
    {P : Presentation} {M : Realization P} {s D b l : ℕ} {hM : NilSize M s D}
    {g : G → M.G × M.G} (hg : CodedGraph e hM b l g) :
    ∃ (z : GraphCode (Fin P.dim) (D^graphPower P.dim b)) (φ : M.G ≃* M.G) (q : ℕ),
      EffectiveCode hM z φ ∧ 0 < q ∧ q ≤ D^b ∧ FixedGraph e hM b l g φ q := by
  obtain ⟨z,φ,hi,hj,ε,f,γ,hε,hf,hγ,h₁,h₂,h₃,h₄,⟨q,hq,hq',hr⟩,h₅,h₆,h₇⟩ := hg
  exact ⟨z,φ,q,⟨hi,hj⟩,hq,hq',ε,f,γ,hε,hf,hγ,h₁,h₂,h₃,h₄,hr,h₅,h₆,h₇⟩

set_option maxHeartbeats 1500000 in
/-- The finite table need not remember the edge-dependent origins or
the real automorphisms. An implemented code determines its automorphism
uniquely. -/
theorem select_graph {P : Presentation} {M : Realization P}
    {s D b : ℕ} (hM : NilSize M s D) {I T : Finset G}
    {E : Arcs I T} {F : ↥I → G → ℂ} {h Q N : ℕ}
    {L X B C : ℝ} {clear : ↥I × ↥T → Prop}
    (hD : 3 ≤ D) (hc : 0 < C) (hx : 512*C ≤ D)
    (hr : Rich I T E F h Q N L X B C ((2*D:ℝ)^5)⁻¹)
    (hs : Selectable I T E F h Q N L X B C ((2*D:ℝ)^5)⁻¹ clear)
    (R : (M.G ≃* M.G) → ℕ → ℕ → ((↥I × ↥T) × (↥I × ↥T)) → Prop)
    (hv : ∀ a ∈ E, clear a.1 → clear a.2 →
      ∃ (z : GraphCode (Fin P.dim) (D^graphPower P.dim b)) (φ : M.G ≃* M.G) (d q : ℕ),
        EffectiveCode hM z φ ∧ 0 < d ∧ d ≤ D^2 ∧ 0 < q ∧ q ≤ D^b ∧ R φ d q a) :
    ∃ (z : GraphCode (Fin P.dim) (D^graphPower P.dim b)) (φ : M.G ≃* M.G) (d q : ℕ),
      EffectiveCode hM z φ ∧ 0 < d ∧ d ≤ D^2 ∧ 0 < q ∧ q ≤ D^b ∧
      ∃ side : ↥I → Bool, ∃ A ⊆ E, ∃ S η, Network A S η ∧
        1 ≤ η*(D:ℝ)^(graphColourPower P.dim b + 6) ∧
        ∀ a ∈ A, (side a.1.1 = true ∧ side a.2.1 = false ∧ R φ d q a) ∨
          (side a.2.1 = true ∧ side a.1.1 = false ∧ R φ d q a.swap) := by
  let Z := GraphCode (Fin P.dim) (D^graphPower P.dim b)
  let Y := Finset.univ.filter fun z : Z => ∃ φ, EffectiveCode hM z φ
  let U := Y ×ˢ (Finset.Icc 1 (D^2) ×ˢ Finset.Icc 1 (D^b))
  have hy : Y.card ≤ D^menuPower P.dim b :=
    (Finset.card_le_univ _).trans (menu_bound P.dim b hD)
  have hu : U.card ≤ D^graphColourPower P.dim b := by
    simp only [U,Finset.card_product,Nat.card_Icc,Nat.add_sub_cancel,graphColourPower,pow_add]
    exact Nat.mul_le_mul_right _ hy
  let V (y : Z × ℕ × ℕ) (a : (↥I × ↥T) × (↥I × ↥T)) :=
    ∃ φ, EffectiveCode hM y.1 φ ∧ R φ y.2.1 y.2.2 a
  have hm (a) (ha : a ∈ E) (_ : rationalBelow a.1.2.val ≠ rationalBelow a.2.2.val)
      (hl : clear a.1) (hr : clear a.2) : ∃ y ∈ U, V y a := by
    obtain ⟨z,φ,d,q,hz,hd,hd',hq,hq',h⟩ := hv _ ha hl hr
    refine ⟨(z,d,q),?_,φ,hz,h⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,φ,hz⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd,hd'⟩,Finset.mem_Icc.mpr ⟨hq,hq'⟩⟩⟩
  obtain ⟨⟨z,d,q⟩,hz,side,A,hA,S,η,hnet,hη,hcol⟩ :=
    select_colour (by omega) hc hx hr hs U hu V hm
  obtain ⟨hz,hd,hq⟩ := (show z ∈ Y ∧ d ∈ Finset.Icc 1 (D^2) ∧ q ∈ Finset.Icc 1 (D^b) by
    simpa only [U,Finset.mem_product] using hz)
  obtain ⟨φ,hφ⟩ := (Finset.mem_filter.mp hz).2
  obtain ⟨hd,hd'⟩ := Finset.mem_Icc.mp hd
  obtain ⟨hq,hq'⟩ := Finset.mem_Icc.mp hq
  refine ⟨z,φ,d,q,hφ,hd,hd',hq,hq',side,A,hA,S,η,hnet,hη,?_⟩
  intro a ha
  rcases hcol a ha with ⟨hl,hr,ψ,hψ,h⟩ | ⟨hl,hr,ψ,hψ,h⟩
  · exact Or.inl ⟨hl,hr,hψ.1.unique hφ.1 ▸ h⟩
  · exact Or.inr ⟨hl,hr,hψ.1.unique hφ.1 ▸ h⟩

end SarnakK.PrimeTransfer.MarkGraph
