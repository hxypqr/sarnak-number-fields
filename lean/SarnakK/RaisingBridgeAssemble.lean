module

public import SarnakK.RaisingBridgeFit

/-!
# Assemble a lifting experiment from the unconditioned block data

The scalar cost uses the maximum horizontal prime weight, the row
alphabet costs, the two block counts and the variation of harmonic
weights. The chosen set of revealed rows is supplied to the upper
dictionary approximation. No conditional probabilities occur in
the hypotheses on the sampled block geometry.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Information Real
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K] {X V : Type} [Fintype X] [Fintype V]
    {P : Finset (𝓞 K)} {R L : ↥P → Type} [∀ d, Fintype (R d)] [∀ d, Fintype (L d)]
    (F : LabelData X R L) {s δ : ℝ} (G : HarmonicGrid K V F.p s δ)
    {H : ℝ} (W : RowWords V R L H) (D : 𝓞 K → ℂ)

variable {Y U : Set (𝓞 K → ℂ)} {M e : ℝ} (S : AtomWindow Y M)
    {O : Type} (o : X → O)

variable [Nonempty V] {A C : ℝ}

def RowWords.residueKernel (hu : F.u = uniformResidue R) (hc : BlockCounts W.q A C) :
    ResidueKernel F.u where
  K := blockOverlap W.q
  A := A
  C := C
  hA := hc.hA
  hC := hc.hC
  nonneg := (hc.kernel W.q).nonneg
  bounded := (hc.kernel W.q).bounded
  symmetric := (hc.kernel W.q).symmetric
  diagonal := (hc.kernel W.q).diagonal
  mean := by rw [hu]; exact hc.mean W.q

def samplingBudget (s δ B H M A C L m θ Z n e : ℝ) : Prop :=
  let g := s * H^2 * max C 1
  let z := 2 * (δ * s * B^2) + 2 / n * (H * M)^2
  let D := √(4 * (m * (log L + Z / θ)))
  let Q := L * (C ^ 2 + m * A * C)
  let R := 2 * √(D * Q) + 2 * C * D + √((√Q + C) * (2 * A * (θ * Z)))
  z + g * D ≤ e ∧ z + g * R ≤ e

variable {F G W D S}

set_option maxHeartbeats 1100000 in
theorem RowRealization.select_wave (h : RowRealization F G W D)
    {B a r L₀ m θ : ℝ} {D₀ : 𝓞 K → ℂ}
    (hP : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hu : F.u = uniformResidue R) (hc : BlockCounts W.q A C)
    (hS : ∀ x v, G.site x v ∈ S.sites)
    (hH : 0 ≤ H) (hH' : H ≤ B) (hB : ∀ d : ↥P, OrdinaryLaw.mass d.val * H ≤ B)
    (hd : WaveCost U a D) (hr : ∀ x, ‖D x - D₀ x‖ ≤ r) (hr' : (r * M)^2 ≤ e^2)
    (c : ↥P → ℝ) (hL : 0 < L₀) (hdens : ProductDensity F.p F.b F.u L₀)
    (hm : 0 ≤ m) (hw : ∀ i, F.w i ≤ m) (ht : 0 < θ)
    (hcost : ∀ d, log (Fintype.card (R d × L d)) ≤ c d)
    (hbudget : samplingBudget s δ B H M A C L₀ m θ (∑ d, F.w d * c d) P.card e)
    (hfit : ∀ U' : Finset ↥P, ∑ d ∈ U', c d ≤ (∑ d, F.w d * c d) / θ →
      Nonempty (GridFit F G W S (revealLabels F.label U') e)) :
    ∃ E : LiftExperiment (PairIndex X R L) (LabelIndex X R L) (ResidueIndex X R),
      Nonempty (WaveSample E P U S D₀ a H e) := by
  let Q := W.residueKernel F hu hc
  obtain ⟨U',hU',hJ,hb⟩ := select_sample F Q c hL hdens hm hw ht hcost
  obtain ⟨Y'⟩ := hfit U' hU'
  have hg : 0 ≤ s * H^2 := mul_nonneg G.scale (sq_nonneg _)
  have hg₁ : s * (H^2 * C) ≤ s * H^2 * max C 1 := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) hg
  have hg₂ : s * H^2 ≤ s * H^2 * max C 1 :=
    le_mul_of_one_le_right hg (le_max_right _ _)
  exact ⟨_, h.waveSample hP hu hc (fun _ => rfl) hS hH hH' hB hd hr hr' hb hg₁ hg₂
    le_rfl hbudget.1 hbudget.2 Y'⟩

end SarnakK.PrimeTransfer
