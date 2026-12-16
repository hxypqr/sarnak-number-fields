module

public import SarnakK.RowBridgePrimeFit
public import SarnakK.RowBridgeRegister
public import SarnakK.LawEntropyTimed

/-!
# Replacing the clipped shifted target by the original prediction in a fitting bill
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
variable {V T J : Type} [Fintype V] [Fintype T] [DecidableEq T] [Fintype J]
    {q : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ q)]
    {P : T → Ideal (𝓞 K)} [∀ i, Fintype (𝓞 K ⧸ P i)]

theorem TimedSamples.target_eq (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R l atTop) (v : V → 𝓞 K) :
    ∀ᵐ y ∂μ, readWord (shiftedTarget e v (predictionWord μ) y) =
      fun x => prediction μ (v x : K) y := by
  filter_upwards [ae_all_iff.mpr fun x => h.clipped_shift hΩ hb hR (v x),
    ae_all_iff.mpr fun x => clipped_ae μ (v x)] with y h₁ h₂
  exact funext fun x => (h₁ x).trans (h₂ x)

theorem TimedSamples.table_integrable (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0) (hR : Tendsto R l atTop)
    (hq : q ≠ ⊥) (hN : ∀ i, P i ≠ ⊥) (v : V → 𝓞 K)
    (W : (𝓞 K ⧸ q) → V → ℝ) (pick : Y → J)
    (hmeas : ∀ j, MeasurableSet {y | pick y = j})
    (F : (𝓞 K ⧸ q) → J → (∀ i, 𝓞 K ⧸ P i) → V → T → ℝ) :
    Integrable (timedBill e hq P hN v W
      (fun y => F (readIdeal e q hq y.2) (pick y) (readRows e P hN y))
      (shiftedTarget e v (predictionWord μ))) μ := by
  let w (y : Y) (x : V) := prediction μ (v x : K) y
  have hi (x : V) : Integrable (fun y => w y x) μ :=
    Integrable.of_bound (prediction_measurable μ _).aestronglyMeasurable 1
      ((prediction_bound μ _).mono fun _ hx => by rwa [Real.norm_eq_abs])
  let F' (a : (𝓞 K ⧸ q) × J × (∀ i, 𝓞 K ⧸ P i)) (y : Y) :=
    fitBill (W a.1) (markVector (residueHit (required P v)) a.2.2)
      (F a.1 a.2.1 a.2.2) (w y)
  have hF (a) : Integrable (F' a) μ :=
    fitBill_integrable _ _ _ _ hi (fun x => prediction_integrable_sq μ _)
  have hx := record_atoms (measurableSet_timed_residue e hq)
    (record_atoms hmeas (measurableSet_readRows e P hN))
  refine (record_integrable hx F' hF).congr ?_
  filter_upwards [h.target_eq hΩ hb hR v] with y hy
  simp only [timedBill,hy]
  rfl

end SarnakK.OrdinaryLaw
