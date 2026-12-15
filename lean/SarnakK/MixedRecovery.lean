module

public import SarnakK.SampleBound
public import SarnakK.SamplePath
public import SarnakK.DenseTests

/-!
# Ordinary recovery with auxiliary randomness

The Haar residue is kept as the inner average. Time and all additional
choices may have an arbitrary probability law at each scale. The fit
and the two-band estimates are required in mean. No fixed realization
of the auxiliary randomness has to approximate the ordinary moment.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory PrimeClasses
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {W : ℕ → Set (ℤ → ℂ)} {s : Finset (𝓞 K)} {j : 𝓞 K}

structure MixedRows (B : RowFrame e s.card) (W : ℕ → Set (ℤ → ℂ)) (j : 𝓞 K) where
  Y : ℕ → Type
  [meas : ∀ n, MeasurableSpace (Y n)]
  μ : ∀ n, Measure (Y n)
  [prob : ∀ n, IsProbabilityMeasure (μ n)]
  row : ∀ n, Y n → RowSample B n
  loss : ℕ → ∀ n, Y n → ℝ
  good : ∀ n, ∀ᵐ y ∂μ n,
    (row n y).Good W s j (fun c => loss c n y)
  integrable : ∀ n, Integrable (fun y => (row n y).value s) (μ n)
  finite : ∀ c n, Integrable (loss c n) (μ n)
  nonneg : ∀ c n, ∀ᵐ y ∂μ n, 0 ≤ loss c n y
  fitted : Tendsto (fun n => ∫ y, loss 0 n y ∂μ n) atTop (𝓝 0)
  bands : ∀ c : ℕ, ∃ b : ℕ → ℝ, Nonempty (WeightedDescent.Preparation b) ∧
    ∀ᶠ n in atTop, (∫ y, loss (c+1) n y ∂μ n) ≤ b n

namespace MixedRows
variable {B : RowFrame e s.card} (D : MixedRows (s := s) B W j)

def moment (n : ℕ) : ℂ :=
  letI := D.meas n
  ∫ y, (D.row n y).value s ∂D.μ n

theorem small_loss (c : ℕ) :
    letI := D.meas
    Tendsto (fun n => ∫ y, D.loss c n y ∂D.μ n) atTop (𝓝 0) := by
  let _ := D.meas
  cases c with
  | zero => exact D.fitted
  | succ c =>
    obtain ⟨b, ⟨p⟩, hb⟩ := D.bands c
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds p.decay
      (Eventually.of_forall fun n => integral_nonneg_of_ae (D.nonneg (c+1) n)) hb

/-- Uniform persistence of the mixed moment would select one sequence
of deterministic rows violating the prime-record cancellation theorem. -/
theorem no_bias
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : 2 ≤ s.card) (hj : j ∈ s) (hsum : LogPrimeAsymptotic B.T B.P)
    (hvol : KaiVolumeInput K
      (translateWindow (fun R => cube e (B.side R + 1)) B.offset) s.card)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ n, ε ≤ ‖D.moment n‖) : False := by
  let _ := D.meas
  let _ := D.prob
  obtain ⟨y, hy, ht⟩ := select_path D.μ (fun n y => (D.row n y).value s) D.loss
    D.integrable D.finite (Good := fun n y => (D.row n y).Good W s j (fun c => D.loss c n y))
    (fun n => (D.good n).mono fun y hy => ⟨hy, (D.row n y).value_bound s hy.amplitude hy.bounded⟩)
    D.nonneg D.small_loss hε h
  have hc := RowSample.path_limit hi hs hj hsum hvol (fun n => D.row n (y n))
    (fun c n => D.loss c n (y n)) (fun n => (hy n).1) ht
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hc (ε / 2) (half_pos hε)).exists
  rw [dist_zero_right] at hn
  exact (hy n).2.not_gt hn

end MixedRows

/-- The approximation is only required for the integrated product.
The analytic inputs are applied to the actual frame. -/
def MixedRealization (K : Type) [Field K] [NumberField K]
    (W : ℕ → Set (ℤ → ℂ)) : Prop :=
  ∀ e : Coordinates K, LocalUniformity e →
    ∀ Ω : Set (Fin (Module.finrank ℚ K) → ℝ), Bornology.IsBounded Ω →
    volume (frontier Ω) = 0 → ∀ s : Finset (𝓞 K), s.Nonempty → Even s.card →
    ∀ R : ℕ → ℝ, Tendsto R atTop atTop → ∀ ε : ℝ, 0 < ε →
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∃ j ∈ s, ∃ B : RowFrame e s.card,
      LogPrimeAsymptotic B.T B.P ∧ KaiVolumeInput K
        (translateWindow (fun R => cube e (B.side R + 1)) B.offset) s.card ∧
      ∃ D : MixedRows (s := s) B W j, ∃ c : ℂ, ∀ n,
        ‖(evenAverage e Ω s (R (φ n)) : ℂ) - c * D.moment n‖ ≤ ε

theorem even_of_mixtures
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hr : MixedRealization K W) : EvenRecovery K := by
  intro e hloc Ω hΩ hb s hne he
  change Tendsto (evenAverage e Ω s) atTop (𝓝 0)
  have hs : 2 ≤ s.card := by
    have hp := Finset.card_pos.mpr hne
    obtain ⟨m,hm⟩ := he
    omega
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  by_contra hbad
  have hx (n : ℕ) : ∃ r : ℝ, (n : ℝ) ≤ r ∧ ε ≤ dist (evenAverage e Ω s r) 0 := by
    by_contra! hsmall
    exact hbad ((eventually_ge_atTop (n : ℝ)).mono fun r hr => hsmall r hr)
  choose R hR hfail using hx
  have ht : Tendsto R atTop atTop :=
    tendsto_atTop_mono hR tendsto_natCast_atTop_atTop
  obtain ⟨φ,_,j,hj,B,hsum,hvol,D,c,ha⟩ :=
    hr e hloc Ω hΩ hb s hne he R ht (ε/2) (half_pos hε)
  apply D.no_bias hi hs hj hsum hvol (ε := ε / 2 / (‖c‖ + 1)) (by positivity)
  intro n
  have hnorm := norm_add_le ((evenAverage e Ω s (R (φ n)) : ℂ) - c * D.moment n)
    (c * D.moment n)
  rw [sub_add_cancel, Complex.norm_real, norm_mul] at hnorm
  have hn := hfail (φ n)
  rw [dist_zero_right] at hn
  rw [div_le_iff₀ (by positivity)]
  linarith only [hn, hnorm, ha n, norm_nonneg (D.moment n)]

theorem both_of_sparse_and_mixtures
    (hi : ∀ r : ℕ, 2 ≤ r → IntervalInverse W r)
    (hs : Hecke.Hypothesis K → ∀ e : Coordinates K, SparseTests e (pulledTests e W))
    (hr : MixedRealization K W) : Theorem12 K ∧ Theorem11 K :=
  both_of_even_recovery
    (fun hK e => shortBoxInput_of_interval e hi (maximalTestDecay_of_sparse (hs hK e)))
    (even_of_mixtures hi hr)

end SarnakK
