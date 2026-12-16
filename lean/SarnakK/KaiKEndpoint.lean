module

public import SarnakK.KaiKZeroFree
public import SarnakK.AnalyticKInversion
public import SarnakK.KaiKCardinal
public import SarnakK.KaiKWeights

/-!
# The dynamical and arithmetic statements with nonvanishing alone
-/

@[expose] public section
noncomputable section
namespace SarnakK
open Filter Topology MeasureTheory Hecke
open scoped Classical NumberField

variable {K X : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

/-- Once the classical theta transformation has been supplied,
continuation and the simple-pole assertion are no longer hypotheses
on the zero-free region. -/
theorem theorem11_iff_nonvanishing (hθ : ThetaInversion K) :
    Theorem11 K ↔ (ZeroFreeGerms K → ∀ e : Coordinates K, UniformSarnak e) := by
  unfold Theorem11
  rw [hypothesis_iff_zeroFree hθ.completed hθ.trivial]

theorem theorem12_iff_nonvanishing (hθ : ThetaInversion K) :
    Theorem12 K ↔ (ZeroFreeGerms K → ∀ e : Coordinates K, OrdinaryChowla e) := by
  unfold Theorem12
  rw [hypothesis_iff_zeroFree hθ.completed hθ.trivial]

/-- The cardinality-normalized corollary with the finite-open-cover test.
The entropy basis need not coincide with the one defining the window. -/
theorem Theorem11.cardinal_open_cover (h : Theorem11 K)
    (hθ : ThetaInversion K) (hz : ZeroFreeGerms K)
    (e e' : Coordinates K) (Ω : Set (Fin dK → ℝ)) (hb : Bornology.IsBounded Ω)
    (hbd : volume (frontier Ω) = 0) (hv : 0 < volume.real Ω) (w : Weight)
    [MetricSpace X] [CompactSpace X] (T : 𝓞 K → X → X) (hT : IsContinuousAction T)
    (ht : OpenCoverZero (cube e') T) (F : X → ℂ) (hf : Continuous F) :
    Tendsto (fun R => ⨆ x, ‖(∑ n ∈ region e Ω R, (weight w n : ℂ) * F (T n x)) /
      ((region e Ω R).card : ℂ)‖) atTop (𝓝 0) :=
  h.cardinal ((hypothesis_iff_zeroFree hθ.completed hθ.trivial).mpr hz)
    e Ω hb hbd hv w T hT (ht.spanning.changeBasis hT e) F hf

end SarnakK
