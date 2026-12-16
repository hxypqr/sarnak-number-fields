module

public import SarnakK.TimedExchange
public import SarnakK.TimedMoment

/-!
# Restricting a prime slice to a prescribed source window

Allow a single target window to contain many different dilates.
The indicator on the target depends only on time and the chosen
multiplier. It is unchanged by any integral shift.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "Y" => TimedOrbit K

def timeMask (e : Coordinates K) (Ω : Set V) (p : 𝓞 K) (t : V) : ℝ :=
  if hp : p ≠ 0 then
    (closure Ω).indicator (fun _ => (1:ℝ)) ((timeMulEquiv e hp).symm t)
  else 0

theorem timeMask_measurable (e : Coordinates K) (Ω : Set V) (p : 𝓞 K) :
    Measurable (timeMask e Ω p) := by
  unfold timeMask
  by_cases hp : p ≠ 0
  · simp only [dite_eq_left hp]
    have hm : Measurable ((closure Ω).indicator (fun _ => (1:ℝ))) :=
      measurable_const.indicator isClosed_closure.measurableSet
    exact hm.comp (timeMulEquiv e hp).symm.continuous.measurable
  · simp only [dite_eq_right hp]
    exact measurable_const

theorem timeMask_bound (e : Coordinates K) (Ω : Set V) (p : 𝓞 K) (t : V) :
    |timeMask e Ω p t| ≤ 1 := by
  unfold timeMask
  split
  · rw [Set.indicator]
    split <;> norm_num
  · norm_num

theorem timeMask_mul (e : Coordinates K) (Ω : Set V) {p : 𝓞 K} (hp : p ≠ 0)
    (x : Y) (F : Y → ℝ) :
    timeMask e Ω p (timedDilate e p x).1 * F x =
      {y : Y | y.1 ∈ closure Ω}.indicator F x := by
  rw [timeMask,dite_eq_left hp]
  change (closure Ω).indicator (fun _ => (1:ℝ))
    ((timeMulEquiv e hp).symm (timeMulEquiv e hp x.1)) * _ = _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  by_cases hx : x.1 ∈ closure Ω <;> simp [Set.indicator,hx]

variable {e : Coordinates K} {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem TimedSamples.masked_map (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    {p : 𝓞 K} (hp : p ≠ 0) (hs : Ω ⊆ (timeMul e p) ⁻¹' Ψ)
    (g : Y → ℝ) (hg : Measurable g) :
    (∫ x, markBase e p (timedData K x) * (timeMask e Ω p x.1 * g x) ∂ν) =
      ∫ z, g (timedDilate e p z) ∂μ := by
  have ht := timeMul_preimage_bounded e hp hΨ
  obtain ⟨ρ,hρ,_⟩ := timed_limit e _ ht R U hR
  have eq := hν.marked_integral hΨ hR hp hρ (fun x => timeMask e Ω p x.1 * g x)
    (((timeMask_measurable e Ω p).comp measurable_fst).mul hg)
  have hA : MeasurableSet {x : Y | x.1 ∈ closure Ω} :=
    measurable_fst isClosed_closure.measurableSet
  rw [eq,← h.restrict ht hs hb hR hρ,← integral_indicator hA]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    timeMask_mul e Ω hp x (fun y => g (timedDilate e p y)))

end SarnakK.OrdinaryLaw
