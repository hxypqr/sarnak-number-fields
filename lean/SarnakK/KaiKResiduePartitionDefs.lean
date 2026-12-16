module

public import SarnakK.KaiKResidueGeoDefs

/-! # Disjoint small cells with anchors outside the thin slabs -/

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
local notation "J" => Fin (Module.finrank ℚ K)

def Partition (e : Coordinates K) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ D : ℕ in atTop, ∀ {N : ℕ}, D^4 ≤ N →
    ∀ (z : R) (l : ℕ), (∀ x ∈ cube e l, z+x ∈ centredBox e N) →
      ∃ T : Finset R,
        (∀ t ∈ T, t ∈ centredBox e N ∧ Good N D t ∧ cell e t (N/D^4) ⊆ cell e z l) ∧
        (T : Set R).PairwiseDisjoint (fun t => cell e t (N/D^4)) ∧
        (T.card : ℝ) ≤ C * (D:ℝ)^(4*dK) ∧
        ((cell e z l \ T.biUnion (fun t => cell e t (N/D^4))).card : ℝ) * D ≤ C * (N:ℝ)^dK

end SarnakK.PrimeClasses.Kai.Vaughan.Residue
