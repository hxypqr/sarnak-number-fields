module

public import SarnakK.PinnedRow
public import SarnakK.FiniteMixture

/-!
# Integrate out the random point and the common CRT period

The integral identity holds for every dictionary selector. Only
the fit and upper tests will require a good selector.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter Topology MeasureTheory
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {k : ℕ} (B : RowFrame e k) (n : ℕ)
    {Ω Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)} {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {μ ν : Measure (TimedOrbit K)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (j : 𝓞 K) (c : ℝ) (s : Finset (𝓞 K))

theorem predictionMean_integrable :
    Integrable (predictionMean B n Ω ν j c s) ν :=
  integrable_rows (fun i : ↥(B.T n) => fun y =>
    𝔼 x : ↥(cube e (B.P n)), c * rowPrediction e Ω ν s j i.val x.val y) fun i =>
    integrable_rows (fun x : ↥(cube e (B.P n)) => fun y =>
      c * rowPrediction e Ω ν s j i.val x.val y) fun x =>
        (rowPrediction_integrable e Ω ν s j i.val x.val).const_mul c

theorem predictionMean_integral
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hb' : volume (frontier Ψ) = 0) (he : Even s.card) (hP : 0 < B.P n)
    (hp : ∀ p ∈ B.T n, p ≠ 0) (hs : ∀ p ∈ B.T n, Ω ⊆ (timeMul e p) ⁻¹' Ψ) :
    (∫ y, predictionMean B n Ω ν j c s y ∂ν) = c * predictedMoment μ s := by
  let _ := B.inh n
  have hX : Nonempty ↥(cube e (B.P n)) :=
    Finset.nonempty_coe_sort.mpr (Finset.card_pos.mp (by rw [card_cube]; positivity))
  let f (i : ↥(B.T n)) (x : ↥(cube e (B.P n))) (y : Y) :=
    c * rowPrediction e Ω ν s j i.val x.val y
  have hi (i x) : Integrable (f i x) ν :=
    (rowPrediction_integrable e Ω ν s j i.val x.val).const_mul c
  have hv (i x) : (∫ y, f i x y ∂ν) = c * predictedMoment μ s := by
    unfold f
    rw [integral_const_mul,h.row_identity hΩ hb hR hν hΨ hb' (hp _ i.property)
      (hs _ i.property) s he j x.val]
  have hg (i) : (∫ y, 𝔼 x, f i x y ∂ν) = c * predictedMoment μ s := by
    rw [integral_rows _ (hi i)]
    simp only [hv,Fintype.expect_const]
  exact (integral_rows (fun i y => 𝔼 x, f i x y) (fun i => integrable_rows _ (hi i))).trans
    (by simp only [hg,Fintype.expect_const])

set_option maxHeartbeats 800000 in
theorem pinned_integral (pick : Y → B.J n)
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hb' : volume (frontier Ψ) = 0) (he : Even s.card) (hP : 0 < B.P n)
    (hp : ∀ p ∈ B.T n, p ≠ 0) (hs : ∀ p ∈ B.T n, Ω ⊆ (timeMul e p) ⁻¹' Ψ)
    (hm : 0 < ν.real Set.univ) :
    Integrable (fun y => (pinnedRow B n Ω ν j c pick y).value s) (unitMass ν) ∧
    (∫ y, (pinnedRow B n Ω ν j c pick y).value s ∂unitMass ν) =
      (((ν.real Set.univ)⁻¹ * (c * predictedMoment μ s) : ℝ) : ℂ) := by
  let _ := B.qall n
  have hstat := hν.stationary hΨ hb' hR
  let g := predictionMean B n Ω ν j c s
  let f (y : Y) := 𝔼 z : B.Period n, g (pinnedPoint B n y z)
  have hg : Integrable g ν := predictionMean_integrable B n j c s
  have hf : Integrable f ν := pin_integrable e _ (rowIdeal_ne B n) hstat g hg
  have ha : (fun y => (pinnedRow B n Ω ν j c pick y).value s) =ᵐ[unitMass ν]
      (fun y => (f y : ℂ)) :=
    unitMass_ae (pinnedRow_value B n Ω ν j c pick s hν hstat)
  have hu : (∫ y, f y ∂ν) = c * predictedMoment μ s :=
    (pin_integral e _ (rowIdeal_ne B n) hstat g hg).trans
      (predictionMean_integral B n j c s h hΩ hb hR hν hΨ hb' he hP hp hs)
  refine ⟨(unitMass_integrable hm hf).ofReal.congr ha.symm,?_⟩
  rw [integral_congr_ae ha,integral_complex_ofReal,unitMass_integral,hu]

end SarnakK.OrdinaryLaw
