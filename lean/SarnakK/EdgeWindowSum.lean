module

public import SarnakK.EdgeWindow
public import SarnakK.EdgeBlend
public import SarnakK.CharBridgeClose

/-!
# Opening the normalized label sum as a smooth prime-element sum
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K
open ColourMatrix Frequency
open scoped ContDiff

variable (A : BallSupply K) {Q b : ℕ}

def edgeCharacter (η : MulChar (labelRing K b) ℂ) (Q : ℕ)
    (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) : ℂ :=
  ∑ p : ↥(A.T Q), archPhase σ t p.val * (edgeAtom A Q p.val : ℂ) *
    η (reduceLabel K b p.val)

theorem edgeCharacter_value (hQ : 0 < Q) (η : MulChar (labelRing K b) ℂ)
    (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) :
    edgeCharacter A η Q σ t =
      (∑' p : PrimeElement K, archPhase σ t p.val * Hecke.primeWeight η
        (edgeTest A) Q p) / (((Q:ℝ)^dK:ℝ):ℂ) := by
  let f (q : ↥(A.T Q)) : PrimeElement K := ⟨q.val,(A.bounds _ _ q.property).1⟩
  have hf : Function.Injective f :=
    fun _ _ h => Subtype.ext (congrArg (fun p : PrimeElement K => p.val) h)
  let g (p : PrimeElement K) := archPhase σ t p.val * Hecke.primeWeight η (edgeTest A) Q p
  have hs : Function.support g ⊆ Set.range f := by
    intro p hp
    have h : edgeTest A ((Q:ℝ)⁻¹ • arch K p.val) ≠ 0 := by
      intro h0
      exact hp (by unfold g; rw [Hecke.primeWeight,h0,mul_zero,mul_zero])
    exact ⟨⟨p.val,(A.full _ _).mpr ⟨hQ,p.property,edgeTest_ball A h⟩⟩,rfl⟩
  change _ = (∑' p, g p) / _
  rw [← hf.tsum_eq hs,tsum_fintype,Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  change _ = archPhase σ t q.val * ((Real.log (Ideal.absNorm (Ideal.span {q.val}) : ℝ) : ℂ)
    * η (reduceLabel K b q.val) * (windowBump (stripBump A 0) ((Q:ℝ)⁻¹ • arch K q.val)
      • (1:ℂ))) / _
  rw [edgeAtom,Complex.ofReal_div,Complex.ofReal_mul,Complex.real_smul]
  ring

theorem edgeCharacter_amp (R : ArchPeriod K) [MeasurableSpace R.Torus]
    (μ : Measure R.Torus) (v : C(R.Torus,ℂ)) (η : MulChar (labelRing K b) ℂ)
    (ξ : R.Torus →ₜ* Circle) {σ : ↥(normOne K) →ₜ* Circle} {t : ℝ}
    (hc : ξ.comp R.project = polarChar σ t) :
    (∑ p : ↥(A.T Q), amp μ v (fun i : ↥(A.T Q) => R.point i.val)
      (fun i => edgeAtom A Q i.val) ξ p * η (reduceLabel K b p.val)) =
      CompactFourier.coeff μ v ξ * edgeCharacter A η Q σ t := by
  unfold edgeCharacter
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hp : p.val ≠ 0 := fun he => (A.bounds _ _ p.property).1.ne_zero (by simp [he])
  have he : (ξ (R.point p.val):ℂ) = archPhase σ t p.val := by
    change (ξ.comp R.project (embedUnit p.val):ℂ) = _
    rw [hc,polarChar_eval σ t hp]
  simp only [amp,he,mul_assoc]

end SarnakK.PrimeTransfer
