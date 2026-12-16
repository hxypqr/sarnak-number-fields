module

public import SarnakK.MarkWaveUniform
public import SarnakK.RowSignScale

/-!
# The two end tests in the long-slice detection argument
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer

variable {K : Type} [Field K] [NumberField K]

def extendWord {A : Type} {B : Finset A} (F : ↥B → ℂ) (x : A) : ℂ :=
  if h : x ∈ B then F ⟨x,h⟩ else 0

theorem extendWord_unit {A : Type} {B : Finset A} {F : ↥B → ℂ}
    (hF : unit F) (x : A) (hx : x ∈ B) : ‖extendWord F x‖ ≤ 1 := by
  rw [extendWord,dite_eq_left hx]
  exact hF _

def LocalProbe (e : Coordinates K) (S : Set (𝓞 K → ℂ)) (k : ℕ) (P : Finset (𝓞 K))
    (N s : ℕ) (t η : ℝ) : Prop :=
  ∀ F : ↥(cube e N) → ℂ, unit F → ∀ d : ↥P, ∀ r : LatticeClass d.val,
    strong (cubeClasses e P N) (cutRows e S k P N) F (t/8) d r →
      η ≤ complexBoxUniformity (sliceSupport (cube e N) d.val r) s
        (fun u => extendWord F (slicePoint (cube e N) d.val r u)) ^ (2^s:ℕ)

def GlobalProbe (e : Coordinates K) (N s : ℕ) (W : Set (↥(cube e N) → ℂ))
    (η τ : ℝ) : Prop :=
  ∀ F : ↥(cube e N) → ℂ, unit F →
    η ≤ complexBoxUniformity (cube e N) s (extendWord F) →
      ∃ w ∈ W, unit w ∧ τ/2 * Fintype.card ↥(cube e N) ≤ score F w

end SarnakK.PrimeTransfer.MarkWave
