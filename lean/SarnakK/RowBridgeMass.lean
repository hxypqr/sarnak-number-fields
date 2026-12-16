module

public import SarnakK.RowBridgeShape

/-!
# Mass of a sampled time box after a multiplication
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField
open scoped Classical BigOperators

open Metric PrimeTransfer
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}
local notation "dK" => Module.finrank ℚ K
local notation "E" => (Fin (Module.finrank ℚ K) → ℝ)

set_option maxHeartbeats 1500000 in
theorem shaped_mass (hR : Tendsto R (U : Filter ℕ) atTop)
    {a : 𝓞 K} (ha : a ≠ 0) {r : ℝ} (hr : 0 < r)
    {Ω : Set E} (he : Ω = timeMul e a '' closedBall (0 : E) r)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ) :
    μ.real Set.univ = (Ideal.absNorm (Ideal.span {a}) : ℝ) * (2*r)^dK := by
  have hp := mt Ideal.span_singleton_eq_bot.mp ha
  let _ := quotientAlphabet hp
  have hin : (timeMul e a) ⁻¹' Ω = closedBall 0 r := by
    rw [he,Set.preimage_image_eq _ (timeMul_injective e ha)]
  obtain ⟨ν,hν,_⟩ := timed_limit e _ (timeMul_preimage_bounded e ha hΩ) R U hR
  have h₁ := h.marked_integral hΩ hR ha hν (fun _ => (1 : ℝ)) measurable_const
  have h₂ := timed_residue_integral e μ (h.stationary hΩ hb hR) (Ideal.span {a}) hp
    (fun z => if z = 0 then (1:ℝ) else 0)
  simp only [Fintype.expect_eq_sum_div_card,Finset.sum_ite_eq',Finset.mem_univ,
    ite_true,ideal_quotient_card] at h₂
  simp only [mul_one,markBase_timedData e a ha,dividesState,integral_const,smul_eq_mul] at h₁
  rw [hin] at hν
  rw [h₂,hν.closedBox_mass hr hR] at h₁
  have hpos : 0 < (Ideal.absNorm (Ideal.span {a}) : ℝ) := by
    rw [← ideal_quotient_card]
    positivity
  rw [← h₁]
  field_simp

theorem WindowShape.mass {A : EntropyWindow e R U} {a : 𝓞 K} {r : ℝ} {L : ℕ}
    (s : WindowShape e A a r L) (hR : Tendsto R (U : Filter ℕ) atTop) :
    A.law.real Set.univ = (Ideal.absNorm (Ideal.span {a}) : ℝ) * (2*r)^dK :=
  shaped_mass hR s.nonzero s.positive s.region A.bounded A.boundary A.sampled

end SarnakK.OrdinaryLaw
