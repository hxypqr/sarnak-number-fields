module

public import SarnakK.RaisingBridgeNilDense
public import SarnakK.RaisingBridgeArchRate
public import SarnakK.RaisingBridgeDeletion

/-!
# A uniform dimension step for the marked graph argument

The degree may increase when the dimension drops. The complexity
increases by a fixed power. The threshold for the large-prime exponent
is fixed before the length exponent or the number of ordered marks.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke

def markedSignal (A : BallSupply K) (P : Finset (𝓞 K)) (J u : ℕ) : 𝓞 K → ℂ :=
  level P (smoothMark A (stripBump A u) u) J

def NilReduction (A : BallSupply K) (e : Coordinates K) (a b : ℕ) : Prop :=
  ∀ B : ℕ, b ≤ B → ∀ J : ℕ, 2 ≤ J →
    ∀ L β c : ℝ, 1 < L → 0 < β → 0 < c → ∀ r s : ℕ,
    ∃ N M R : ℕ, 0 < N ∧ 0 < M ∧ ∀ᶠ X : ℝ in atTop,
      ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
      ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
      ∀ D : ℕ, i+1 ≤ D → D^N ≤ 2^i →
        NilFamily e (markedSignal A P J u) L X H β c (r+1) s D →
        ArchWitness e (markedSignal A P J u) L X H β c (D^M) R ∨
        NilFamily e (markedSignal A P J u) L X H β c r M (D^M)

def ArchExclusion (A : BallSupply K) (e : Coordinates K) (a b B J : ℕ)
    (L β c : ℝ) (R : ℕ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ᶠ X : ℝ in atTop,
    ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
    ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
    ∀ D : ℕ, i+1 ≤ D → D^N ≤ 2^i →
      ¬ArchWitness e (markedSignal A P J u) L X H β c D R

def NilExclusion (A : BallSupply K) (e : Coordinates K) (a b B J : ℕ)
    (L β c : ℝ) (r s : ℕ) : Prop :=
  ∃ N : ℕ, 0 < N ∧ ∀ᶠ X : ℝ in atTop,
    ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X → gridRadius K i ≤ X →
    ∀ P ⊆ A.T (2^i), 1 ≤ (Real.log (Real.log X))^5 * realMass P →
    ∀ D : ℕ, i+1 ≤ D → D^N ≤ 2^i →
      ¬NilFamily e (markedSignal A P J u) L X H β c r s D

end SarnakK.PrimeTransfer
