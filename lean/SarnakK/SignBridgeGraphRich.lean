module

public import SarnakK.SignBridgeGraphEnergy
public import SarnakK.SignBridgeGraphBipartite

/-!
# An overlap graph with geometry, source and target uniqueness, and density
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkGraph
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer Overlap Frequency Filter

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "G" => 𝓞 K

structure Rich (Z R : Finset G) (E : Finset ((↥Z × ↥R) × (↥Z × ↥R)))
    (F : ↥Z → G → ℂ) (H Q N : ℕ) (L X B C θ : ℝ) : Prop where
  centre : Z ⊆ annulus K L X
  apart : SeparatedCentres Z (N*H)
  pack : (Z.card:ℝ) * (H:ℝ)^dK ≤ C * X^dK
  dense : θ * X^dK * (R.card:ℝ)^2 < E.card * (H:ℝ)^dK
  activeEdges : E ⊆ active (windowPull (annulus K (4*L) (X/Q)) R 1 F)
  unique : UniqueTargets (windowPull (annulus K (4*L) (X/Q)) R 1 F) labelPrime
  symmetric : ∀ e ∈ E, e.swap ∈ E
  distinct : ∀ e ∈ E, e.1.1 ≠ e.2.1 ∧ e.1.2.val ≠ e.2.2.val
  near : ∀ e ∈ E, ∀ φ : K →+* ℂ, ‖φ ((e.2.2.val*e.1.1.val : G) : K) -
    φ ((e.1.2.val*e.2.1.val : G) : K)‖ ≤ 2*(2*(Q:ℝ))*(B*H)
  overlap : ∀ e ∈ E, θ*((H:ℝ)^dK/(Q:ℝ)^dK) ≤
    ‖plain (windowPull (annulus K (4*L) (X/Q)) R 1 F) e‖

variable {e : Coordinates K} {S : Set (𝓞 K → ℂ)} {i u k H N J D : ℕ}
    {A : BallSupply K} {B L X θ C M δ β c : ℝ} {P : Finset (𝓞 K)}

theorem rich_of_dense (g : SlideGeometry e B N) {Q : ℕ}
    (hQ : 0 < Q) (hh : Q ≤ H) (hx : 2*(2*(Q:ℝ))*(B*H) < X/L)
    {Z : Finset G} (hz : Z ⊆ annulus K L X) (hs : SeparatedCentres Z (N*H))
    {F : ↥Z → G → ℂ} (hf : ∀ z, LocalCut e S k H z.val (F z))
    (hpack : (Z.card:ℝ) * (H:ℝ)^dK ≤ C * X^dK)
    (hd : θ * X^dK * ((A.T Q).card:ℝ)^2 < (edges L X θ H Q (A.T Q) F).card * (H:ℝ)^dK) :
    Rich Z (A.T Q) (edges L X θ H Q (A.T Q) F) F H Q N L X B C θ := by
  refine ⟨hz,hs,hpack,hd,Finset.filter_subset _ _,g.unique hQ hh hs hf A,?_,?_,?_,?_⟩
  · rintro ⟨a,b⟩ h
    exact Overlap.symmetric _ _ h
  · rintro ⟨a,b⟩ h
    obtain ⟨h₁,h₂,_⟩ := g.edge hQ hx hz hf h
    exact ⟨fun he => h₁ (congrArg Subtype.val he),h₂⟩
  · rintro ⟨a,b⟩ h
    exact (g.edge hQ hx hz hf h).2.2.2
  · rintro ⟨a,b⟩ h
    exact (g.edge hQ hx hz hf h).2.2.1

end SarnakK.PrimeTransfer.MarkGraph
