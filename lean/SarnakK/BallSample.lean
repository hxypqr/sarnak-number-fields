module

public import SarnakK.PinnedIntegral
public import SarnakK.UpperBox
public import SarnakK.BallFrames

/-!
# Normalization of the upper samples

The amplitude uses the lower norm bound in the ball. After
probability normalization the multiplier relating the sampled row
to the predicted moment is independent of the scale and the code.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    (L : UpperBox e Ω R U A) (D : BallCodes A)

theorem codes_positive (n : ℕ) : 0 < D.P n := by
  obtain ⟨i⟩ := D.available n
  exact ((A.full _ _).mp i.property).1

def sampleLaw (n : ℕ) : Measure Y := unitMass (L.law (D.P n) : Measure Y)

theorem sample_mass_positive (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ) :
    0 < (L.law (D.P n) : Measure Y).real Set.univ := by
  rw [L.mass hR (codes_positive D n)]
  exact mul_pos (pow_pos (mul_pos (by norm_num) L.pos) _) (pow_pos
    (Nat.cast_pos.mpr (codes_positive D n)) _)

theorem sample_probability (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ) :
    IsProbabilityMeasure (sampleLaw L D n) :=
  unitMass_prob (sample_mass_positive L D hR n)

def sampleFactor : ℝ := (2 * L.B) ^ dK

theorem sampleFactor_positive : 0 < sampleFactor L :=
  pow_pos (mul_pos (by norm_num) L.pos) _

variable (pick : ∀ n, TimedOrbit K → D.J n) (s : Finset (𝓞 K)) (j : 𝓞 K)

def ballSample (n : ℕ) (y : Y) : RowSample (D.frame e s.card) n :=
  pinnedRow (D.frame e s.card) n Ω (L.law (D.P n)) j
    (3/4 * (D.P n : ℝ)^dK) (pick n) y

theorem ballSample_amplitude (n : ℕ) (y : Y) :
    ∀ p ∈ A.T (D.P n), ‖(ballSample L D pick s j n y).u p‖ ≤ 1 :=
  pinnedRow_amplitude (D.frame e s.card) n Ω (L.law (D.P n)) j
    (3/4 * (D.P n : ℝ)^dK) (pick n)
    (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (codes_positive D n)) _))
    (fun p hp => (A.bounds (D.P n) p hp).2.1) y

theorem ballSample_bounded (n : ℕ) (y : Y) :
    ∀ z i x t, |(ballSample L D pick s j n y).V z i x t| ≤ 1 :=
  pinnedRow_bounded (D.frame e s.card) n Ω (L.law (D.P n)) j
    (3/4 * (D.P n : ℝ)^dK) (pick n) y

set_option maxHeartbeats 1200000 in
theorem ballSample_integral {μ : Measure Y} [IsFiniteMeasure μ]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop) (he : Even s.card) (n : ℕ) :
    Integrable (fun y => (ballSample L D pick s j n y).value s) (sampleLaw L D n) ∧
    (∫ y, (ballSample L D pick s j n y).value s ∂sampleLaw L D n) =
      ((3/4 / sampleFactor L * predictedMoment μ s : ℝ) : ℂ) := by
  have hn := codes_positive D n
  have hp (p : 𝓞 K) (hp : p ∈ A.T (D.P n)) : p ≠ 0 :=
    mt Ideal.span_singleton_eq_bot.mpr (A.bounds _ _ hp).1.ne_zero
  have h₁ := pinned_integral (D.frame e s.card) n j (3/4 * (D.P n : ℝ)^dK) s
    (pick n) h hΩ hb hR (L.samples (D.P n)) Metric.isBounded_closedBall
    ((convex_closedBall _ _).addHaar_frontier volume) he hn hp (L.covers (D.P n))
    (sample_mass_positive L D hR n)
  refine ⟨h₁.1,h₁.2.trans ?_⟩
  rw [L.mass hR hn]
  apply congrArg Complex.ofReal
  unfold sampleFactor
  have hB := L.pos
  field_simp
  <;> ring

end SarnakK.OrdinaryLaw
