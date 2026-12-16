module

public import SarnakK.SeedPrincipal
public import SarnakK.TimedResidue
public import SarnakK.TimedMove

/-!
# Marks and periodic errors on shifted samples

Reading a finer modulus than the principal divisor gives the exact
mark almost everywhere. The same full-measure set works after all
integral shifts: the projection commutes with addition.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory Seed
open scoped NumberField Classical BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {q : Ideal (𝓞 K)} {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
local notation "Y" => TimedOrbit K

theorem TimedSamples.seed_shifted_mark (h : TimedSamples e Ω R l μ)
    (hq : q ≠ ⊥) {d : 𝓞 K} (hd : d ≠ 0) (hr : q ≤ Ideal.span {d}) :
    ∀ᵐ y ∂μ, ∀ i : 𝓞 K, Ideal.Quotient.mk q d ∣ readIdeal e q hq y.2 + Ideal.Quotient.mk q i →
      markBase e d (timedData K (timedShift e i y)) = 1 := by
  have hd' := mt Ideal.span_singleton_eq_bot.mp hd
  filter_upwards [h.readIdeal_factor hq hd' hr] with y hy
  intro i hi
  rw [markBase_timedData e d hd,dividesState]
  apply ite_eq_left
  change readIdeal e _ hd' (shiftState e i y.2) = _
  rw [readIdeal_shiftState,← hy,← Ideal.Quotient.factor_mk hr,← map_add]
  exact (quotient_dvd hr _).mp hi

theorem periodic_integrable (e : Coordinates K) (hq : q ≠ ⊥) (g : (𝓞 K ⧸ q) → ℝ) :
    Integrable (fun y : Y => g (readIdeal e q hq y.2)) μ := by
  let _ := timed_borel K
  let f : CompactOrbit K →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun y => g (readIdeal e q hq y),continuous_readIdeal e q hq g⟩
  let F : Y →ᵇ ℝ := f.compContinuous ⟨Prod.snd,continuous_snd⟩
  exact BoundedContinuousFunction.integrable μ F

end SarnakK.OrdinaryLaw
