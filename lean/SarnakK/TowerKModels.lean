module

public import SarnakK.KaiKOneSource
public import SarnakK.DetectKNonabelian
public import SarnakK.DetectKLineLift

/-!
# A single integral basis and the common inverse family

Only the basis with the prime-weight saving is used. The same collection
of presentations is used at every order and in every number field.
The case of a commutative group in the central estimate is internal.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField PrimeClasses PrimeTransfer MarkWave Malcev
open MarkWave.Lifting MarkWave.Lifting.Bundle.Flag ArchPeriod
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def InverseModels : Prop :=
  ∃ Ψ : ℕ → Presentation → ℕ → Prop, InverseOrders Ψ ∧
    ∃ R : Realizes (AnyOrder Ψ), Sized R ∧ BoundedOrders R

theorem NilsequenceInverse.models (h : NilsequenceInverse) : InverseModels :=
  h.filtered.coordinate.reduction

theorem both_of_models_at {e : Coordinates K} (hi : InverseModels)
    (hv : Kai.CramerSaving e) (hd : ∀ s : ℕ, CentralEstimate e (s*s))
    (hn : CompletedHecke K) : Theorem12 K ∧ Theorem11 K := by
  obtain ⟨Ψ,hI,R,hc,ho⟩ := hi
  refine both_of_one_orders hI hv.quantitative hv.ball_log R hc ho
    (fun s => (show CentralEstimate e (s^2) by simpa only [pow_two] using hd s).detections) ?_
  intro hK
  have hl := hn.conductor hK
  have he := (hn.equation hK).alternative
  have hw := (comparison_windows e hd).nested hK he hl
  exact ⟨hl.broad.low,hw.final_of_log hv.ball_log hK he hl⟩

theorem both_of_models_nonabelian (hi : InverseModels)
    (hv : Hypothesis K → Kai.OneBox K)
    (hd : ∀ s : ℕ, 2 ≤ s → Central.NonabelianEstimate dK (s^2))
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K) :
    Theorem12 K ∧ Theorem11 K := by
  have aux (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    obtain ⟨e,he⟩ := hv hK
    exact both_of_models_at hi he (Central.nonabelian_square hd e) (hn.with_zeta hz)
  exact ⟨fun hK => (aux hK).1 hK,fun hK => (aux hK).2 hK⟩

theorem both_of_models_lines (hi : InverseModels)
    (hv : Hypothesis K → ∃ e : Coordinates K, Kai.CramerSaving e ∧
      ∀ s : ℕ, 2 ≤ s → PolynomialSpace.Horizontal.LineEstimate e (s^2))
    (hn : NonNormCompletedEquation K) (hz : DedekindEquation K) :
    Theorem12 K ∧ Theorem11 K := by
  have aux (hK : Hypothesis K) : Theorem12 K ∧ Theorem11 K := by
    obtain ⟨e,he,hd⟩ := hv hK
    refine both_of_models_at hi he ?_ (hn.with_zeta hz)
    intro s
    rw [← pow_two]
    obtain _ | _ | s := s
    · simpa using (integral_degree_zero e).central
    · simpa using (integral_degree_one e).central
    exact (hd _ (by omega)).central
  exact ⟨fun hK => (aux hK).1 hK,fun hK => (aux hK).2 hK⟩

end SarnakK.Hecke
