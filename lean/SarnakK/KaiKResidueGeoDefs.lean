module

public import SarnakK.KaiKResidueCellWeights
public import SarnakK.KaiKResidueUniform
public import SarnakK.CharBridgeBand
public import SarnakK.KaiKSmallPlace

/-! # Geometry of translated cells away from the coordinate hyperplanes -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeClasses.Kai.Vaughan.Residue
open NumberField Filter PrimeTransfer OrdinaryLaw Hecke MeasureTheory ColourMatrix Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "R" => 𝓞 K
local notation "V" => mixedEmbedding.mixedSpace K
local notation "J" => Fin (Module.finrank ℚ K)

def Good (N D : ℕ) (x : 𝓞 K) : Prop :=
  ∀ w : InfinitePlace K, (N:ℝ)/(2*D) ≤ w (x:K)

def BadBound (e : Coordinates K) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ {N D : ℕ}, 0 < D → D ≤ N →
    ∀ A : Finset R, A ⊆ centredBox e N →
      ((A.filter fun x => ¬ Good N D x).card:ℝ) * D ≤ C * (N:ℝ)^dK

def Geometry (e : Coordinates K) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ᶠ D : ℕ in atTop, ∀ {N : ℕ}, D^4 ≤ N →
    ∀ z ∈ centredBox e N, Good N D z →
      ∃ (u : (𝓞 K)ˣ) (F : V →L[ℝ] (J → ℝ)) (Q : ℝ),
        (∀ x, F (arch K (x*u.val)) = rawTime e x) ∧
        (N:ℝ)/(2*D) ≤ Q ∧ Q ≤ (D:ℝ)*N ∧ ∀ b ∈ Set.Icc (0:ℝ) 1,
          (cellWalls e F Q z (N/D^4) D b).Bounded (((D:ℝ)+1)^8) ∧
          (cellWalls e F Q z (N/D^4) D b).Inside (mixedBand K L)

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
