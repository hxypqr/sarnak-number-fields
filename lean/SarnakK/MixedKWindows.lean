module

public import SarnakK.TowerScreenedConclusion
public import SarnakK.MixedKScreened

/-!
# Single-center screened windows suffice for regular comparisons
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Filter Topology MeasureTheory PrimeTransfer PrimeClasses OrdinaryLaw Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K


open ArchPeriod
local notation "V" => NumberField.mixedEmbedding.mixedSpace K

def VerticalScreenedWindows (e : Coordinates K) : Prop :=
  ∀ A : BallSupply K, ThinBall A →
    ∀ a : ℕ, 0 < a → ∃ b : ℕ, 32 ≤ b ∧ VerticalScreenedReduction A e a b

theorem VerticalScreenedWindows.nested (hK : Hypothesis K) (hn : NonNormContinuation K)
    (hl : ConductorEstimate K) {e : Coordinates K} (h : VerticalScreenedWindows e) :
    NestedWindows e := by
  intro U A hin hA a ha
  obtain ⟨b,hb,hr⟩ := h A hA a ha
  exact ⟨b,hb,((hr.vertical hK hn.norm_alternative hl hin hA ha hb).noHorizontal hA ha (by omega)).regular ha⟩

end SarnakK.Hecke
