module

public import SarnakK.DetectKAbelian

/-!
# Only squared orders from four onward require the central estimate
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Central
open NumberField

variable {K : Type} [Field K] [NumberField K] {s : ℕ}

theorem Estimate.integral (h : Estimate (Module.finrank ℚ K) s) (e : Coordinates K) :
    IntegralCentralEstimate e s :=
  (h.malcev e).adapted.intrinsic.metric.integral

theorem Estimate.central (h : Estimate (Module.finrank ℚ K) s) (e : Coordinates K) :
    CentralEstimate e s :=
  (h.integral e).central

theorem square_integral
    (h : ∀ d : ℕ, 2 ≤ d → Estimate (Module.finrank ℚ K) (d^2))
    (e : Coordinates K) (d : ℕ) : IntegralCentralEstimate e (d^2) := by
  obtain _ | _ | d := d
  · simpa using integral_degree_zero e
  · simpa using integral_degree_one e
  exact (h _ (by omega)).integral e

theorem square_central
    (h : ∀ d : ℕ, 2 ≤ d → Estimate (Module.finrank ℚ K) (d^2))
    (e : Coordinates K) (d : ℕ) : CentralEstimate e (d*d) := by
  rw [← pow_two]
  exact (square_integral h e d).central

theorem square_graphs
    (h : ∀ d : ℕ, 2 ≤ d → Estimate (Module.finrank ℚ K) (d^2))
    (e : Coordinates K) (d : ℕ) : Lifting.Bundle.Flag.GraphDetection e (d^2) :=
  (square_integral h e d).graphs

end SarnakK.PrimeTransfer.MarkWave.Central
