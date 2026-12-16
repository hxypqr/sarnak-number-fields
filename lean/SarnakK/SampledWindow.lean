module

public import SarnakK.CompactLimit
public import SarnakK.WindowConstruction

/-!
# Exterior windows from the compact arithmetic process

The stationary measure is the limit of the empirical lattice measures.
The base of this construction is the full list of integral residues,
with the original Jordan region already fixed. The remaining exterior
approximation concerns the origin only.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory ExteriorWindow
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => CompactOrbit K
local notation "dK" => Module.finrank ℚ K

def OriginApprox (μ : Measure Y) : Prop :=
  ∀ r : K, r ≠ 0 →
    ExteriorProducts.Approx μ (omitting (residueBase K) readSign r)
      (μ[readSign (0 : K) | omitting (residueBase K) readSign 0])

def sampledWindow (e : Coordinates K) (s : Finset (𝓞 K)) (μ : Measure Y)
    [IsFiniteMeasure μ] (hs : ∀ i, MeasurePreserving (shiftState e i) μ μ)
    (ha : OriginApprox μ) : ExteriorWindow s := by
  letI := compactOrbit_borel K
  exact ofStationary s μ readSign (shiftState e) (fun _ => 1) (residueBase_le K)
    (fun r => (continuous_readSign r).measurable)
    (Eventually.of_forall fun x r => abs_readSign_le r x) hs (residueBase_shift e)
    (fun i r => funext (readSign_shiftState e i r))
    measurable_const (integrable_const _) ha

theorem sampledWindow_original (e : Coordinates K) (s : Finset (𝓞 K)) (μ : Measure Y)
    [IsFiniteMeasure μ] (hs : ∀ i, MeasurePreserving (shiftState e i) μ μ)
    (ha : OriginApprox μ) :
    (sampledWindow e s μ hs ha).original = Complex.ofReal (∫ x, signProduct s x ∂μ) := by
  change (∫ x, (1:ℂ) * ∏ i ∈ s, (readSign (i : K) x : ℂ) ∂μ) = _
  rw [← integral_complex_ofReal]
  simp only [signProduct,Complex.ofReal_prod,one_mul]

theorem Samples.approximate_original {e : Coordinates K} {Ω : Set (Fin dK → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure Y} [IsFiniteMeasure μ]
    (h : Samples e Ω R l μ) (hl : l ≤ atTop)
    (hs : ∀ i, MeasurePreserving (shiftState e i) μ μ) (ha : OriginApprox μ)
    (s : Finset (𝓞 K)) {ε : ℝ} (he : 0 < ε) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧
      ∀ n, ‖(evenAverage e Ω s (R (φ n)) : ℂ) - (sampledWindow e s μ hs ha).original‖ ≤ ε := by
  obtain ⟨φ,hφ,hv⟩ := extract_uniform hl (h.moment s) he
  refine ⟨φ,hφ,fun n => ?_⟩
  rw [sampledWindow_original,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact hv n

end SarnakK.OrdinaryLaw
