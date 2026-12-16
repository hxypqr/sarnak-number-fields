module

public import SarnakK.BallSample
public import SarnakK.TraceWeight

/-!
# The marked trace has mean one under the sampled probability measure
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
local notation "dK" => Module.finrank ℚ K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : BallSupply K}


theorem TimedSamples.traceWeight_integral {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    (h : TimedSamples e Ω R l μ) (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    {k : ℕ} (B : RowFrame e k) (n : ℕ) :
    (∫ y, traceWeight e (B.T n) y ∂μ) = μ.real Set.univ := by
  let _ := B.inh n
  let _ := B.qall n
  let g : B.Period n → ℝ := fun z => wordMark (principalRow (B.T n)) z 0
  have he : (𝔼 z, g z) = 1 := wordMark_mean _ _
  have hw := timed_residue_integral e μ hs (rowIdeal B n) (rowIdeal_ne B n) g
  rw [he,mul_one] at hw
  refine Eq.trans (integral_congr_ae ?_) hw
  filter_upwards [h.traceWeight_eq B n] with y hy
  have hz : timedShift e 0 y = y := Prod.ext rfl (shiftState_zero e y.2)
  exact (congrArg (traceWeight e (B.T n)) hz.symm).trans (hy 0)

theorem sample_traceWeight (L : UpperBox e Ω R U A) (D : BallCodes A)
    (hR : Tendsto R (U : Filter ℕ) atTop) (n : ℕ) :
    (∫ y, traceWeight e (A.T (D.P n)) y ∂sampleLaw L D n) = 1 := by
  have h := (L.samples (D.P n)).traceWeight_integral (L.stationary hR _) (D.frame e 0) n
  change (∫ y, traceWeight e (A.T (D.P n)) y ∂(L.law (D.P n) : Measure Y)) = _ at h
  rw [sampleLaw,unitMass_integral,h,inv_mul_cancel₀ (sample_mass_positive L D hR n).ne']

end SarnakK.OrdinaryLaw
