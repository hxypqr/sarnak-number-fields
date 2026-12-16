module

public import SarnakK.BallSample
public import SarnakK.CentredVolume

/-!
# From two single-word estimates to a vanishing joint moment

The residual estimates concern the fit to predictions and the
weighted tests of individual words. No comparison with an unknown
joint correlation is required of the word construction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeClasses
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}
    {s : Finset (𝓞 K)} {W : ℕ → Set (ℤ → ℂ)}

structure BallObservation (L : UpperBox e Ω R U A) (W : ℕ → Set (ℤ → ℂ))
    (s : Finset (𝓞 K)) where
  j : 𝓞 K
  mem : j ∈ s
  D : BallCodes A
  pick : ∀ n, Y → D.J n
  loss : ℕ → ℕ → Y → ℝ
  finite : ∀ c n, Integrable (loss c n) (sampleLaw L D n)
  nonneg : ∀ c n, ∀ᵐ y ∂sampleLaw L D n, 0 ≤ loss c n y
  small : ∀ c, Tendsto (fun n => ∫ y, loss c n y ∂sampleLaw L D n) atTop (𝓝 0)
  fit : ∀ n, ∀ᵐ y ∂sampleLaw L D n,
    (ballSample L D pick s j n y).fit + (ballSample L D pick s j n y).gap s j ≤ loss 0 n y
  test : ∀ n, ∀ᵐ y ∂sampleLaw L D n, ∀ c, ∀ ψ : D.J n → 𝓞 K → ℂ,
    (∀ a, ψ a ∈ pulledTests e W c) → (ballSample L D pick s j n y).score ψ ≤ loss (c+1) n y

variable {L : UpperBox e Ω R U A}

theorem BallObservation.good (Z : BallObservation L W s) (n : ℕ) :
    ∀ᵐ y ∂sampleLaw L Z.D n,
      (ballSample L Z.D Z.pick s Z.j n y).Good W s Z.j (fun c => Z.loss c n y) := by
  filter_upwards [Z.fit n,Z.test n] with y hf ht
  exact ⟨ballSample_amplitude L Z.D Z.pick s Z.j n y,
    ballSample_bounded L Z.D Z.pick s Z.j n y,hf,ht⟩

set_option maxHeartbeats 1500000 in
theorem BallObservation.cancel {μ : Measure Y} [IsFiniteMeasure μ]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hv : CentredCounts e s.card) (hs : 2 ≤ s.card) (he : Even s.card)
    (Z : BallObservation L W s) : predictedMoment μ s = 0 := by
  let _ := sample_probability L Z.D hR
  let row := ballSample L Z.D Z.pick s Z.j
  let a := 3/4 / sampleFactor L * predictedMoment μ s
  have ht (n) := ballSample_integral L Z.D Z.pick s Z.j h hΩ hb hR he n
  by_contra hn
  have ha : a ≠ 0 := mul_ne_zero
    (div_ne_zero (by norm_num) (sampleFactor_positive L).ne') hn
  have hε : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr (by exact_mod_cast ha)
  obtain ⟨y,hy,hsmall⟩ := select_path («Y» := fun _ => TimedOrbit K) (sampleLaw L Z.D)
    (fun n y => (row n y).value s) Z.loss (fun n => (ht n).1) Z.finite
    (Good := fun n y => (row n y).Good W s Z.j (fun c => Z.loss c n y))
    (fun n => (Z.good n).mono fun y hy =>
      ⟨hy,(row n y).value_bound s hy.amplitude hy.bounded⟩)
    Z.nonneg Z.small hε (fun n => le_of_eq (congrArg norm (ht n).2.symm))
  have hc := RowSample.path_limit hi hs Z.mem (Z.D.frame_count e s.card)
    (Z.D.frame_forms e s.card (CentredCounts.input e hv)) (fun n => row n (y n))
    (fun c n => Z.loss c n (y n)) (fun n => (hy n).1) hsmall
  obtain ⟨n,hn'⟩ := (Metric.tendsto_nhds.mp hc _ (half_pos hε)).exists
  rw [dist_zero_right] at hn'
  exact (hy n).2.not_gt hn'

end SarnakK.OrdinaryLaw
