module

public import SarnakK.SignBridgeDamp
public import SarnakK.SignBridgeCarrier

/-!
# Data shared by the finite sequence of clipped levels

The frame uses only the largest dictionary on each side. The two
lowering sets distinguish the smaller and larger coefficient
windows, while the Gram comparisons all use a common placement.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField Filter PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke

structure Frame (e : Coordinates K) (S : Set (𝓞 K → ℂ))
    (Ω T P Q F : Finset (𝓞 K)) (k h g N H : ℕ) (L Y B M ε : ℝ)
    (U : Fin 4 → Set (Space Ω)) where
  active : Finset (𝓞 K)
  layers : Layers Ω P Q T F active
  cost : volume T active ≤ M
  base : ∀ X ∈ cutMesh e S k L Y h, Fits Ω P X
  first : ∀ X ∈ cutMesh e S k L Y N, Fits Ω P X
  second : ∀ X ∈ cutMesh e S k L Y N, Fits Ω Q X
  smaller : Supported (cutMesh e S k L Y g) active
  remove : RemovalAtoms Ω T (cutMesh e S k L Y g) B ε
  original : GramAtoms Ω T P (cutMesh e S k L Y h) B B U
  left : GramAtoms Ω T Q (cutMesh e S k L Y h) B B U
  right : GramAtoms Ω T P (cutMesh e S k L Y H) B B U

structure WindowFamily (e : Coordinates K) (S : Set (𝓞 K → ℂ))
    (Ω T F : Finset (𝓞 K)) (k h H : ℕ) (L Y M : ℝ) : Prop where
  contained : F ⊆ Ω
  cost : volume T F ≤ M
  initial : cells e L Y h ⊆ F
  level : Supported (cutMesh e S k L Y h) F
  larger : Supported (cutMesh e S k L Y H) F
  longSites : annulus K (4*L) (H*Y) ⊆ F

end SarnakK.WeightedDescent.Harmonic
