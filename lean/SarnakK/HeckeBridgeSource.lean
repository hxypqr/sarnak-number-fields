module

public import SarnakK.HeckeBridgePhase
public import SarnakK.HeckeBridgeInitial
public import SarnakK.RaisingBridgeCutRows

/-!
# From integer wave parameters to a clipped model

The compact parameters only have to describe the integer observable
after an affine integer substitution. Constant waves, phases and
the clipping operations are supplied separately.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def integerPullbacks (K : Type) [Field K] [NumberField K] (U : Set (ℤ → ℂ)) :
    Set (𝓞 K → ℂ) :=
  {f | ∃ w ∈ U, ∃ (q : 𝓞 K →+ ℤ) (z : ℤ), ∀ x, f x = w (z+q x)}

variable {e : Coordinates K} {U : Set (ℤ → ℂ)} {k : ℕ}

theorem sourceWaves_subset :
    sourceWaves K U ⊆ phaseHull (integerPullbacks K U ∪ ({1} ∪ {0})) := by
  rintro f ⟨_,rfl|⟨c,hc,rfl|⟨w,hw,q,z,he⟩⟩⟩
  · exact ⟨1,norm_one,0,Or.inr (Or.inr rfl),fun _ => by simp⟩
  · exact ⟨c,hc,1,Or.inr (Or.inl rfl),fun _ => by simp⟩
  exact ⟨c,hc,fun x => w (z+q x),Or.inl ⟨w,hw,q,z,fun _ => rfl⟩,he⟩

theorem sourceWaves_codes (hc : CubeCodes e (integerPullbacks K U) k) :
    ∃ m, CubeCodes e (sourceWaves K U) m := by
  have h := hc.union ((CubeCodes.single e 1).union (CubeCodes.single e 0))
  exact ⟨_,h.phase.subset sourceWaves_subset⟩

theorem sourceWaves_model (hc : CubeCodes e (integerPullbacks K U) k) :
    CutModel e (sourceWaves K U) :=
  ⟨sourceWaves_stable,sourceWaves_unit,⟨1,sourceWaves_one,0,by simp⟩,sourceWaves_codes hc⟩

theorem sourceWaves_of_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (hA : IsCompact A) {C : ℝ} (hC : 0 ≤ C) (l : ℕ)
    (ha : ∀ᶠ h : ℕ in atTop, ∃ a : AdmissibleTests (integerPullbacks K U) → E,
      (∀ u, a u ∈ A) ∧ ∀ u v, ∀ x ∈ cube e h,
        ‖u.val x - v.val x‖ ≤ C*(h:ℝ)^l * dist (a u) (a v)) :
    CutModel e (sourceWaves K U) :=
  sourceWaves_model (CubeCodes.of_compact hA hC l ha)

end SarnakK.PrimeTransfer
