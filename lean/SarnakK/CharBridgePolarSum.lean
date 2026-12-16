module

public import SarnakK.CharBridgeNormMode
public import SarnakK.ShiftedExpansion

/-! # Expansion of the prime sum with a full archimedean character -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open MeasureTheory
variable {b : ℕ}
variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem polar_expansion (t : ℝ) (σ : ↥(normOne K) →ₜ* Circle)
     {η : MulChar (labelRing K b) ℂ}
    {τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ r : ℝ, 0 < r → Summable (fun ν => radialCoeff μ τ W hW ν r))
    (p : PrimeElement K) :
    HasSum (fun ν => rayMode η (normMode t (angularFamily (σ * τ) ν)) (radialCoeff μ τ W hW ν)
      (Q ^ Module.finrank ℚ K) p) (∑' e : (𝓞 K)ˣ, archPhase σ t (unitTranslate p e).val *
        primeWeight η W Q (unitTranslate p e)) := by
  let z := normOsc t (mixedEmbedding.norm (arch K p.val))
  have he (e : (𝓞 K)ˣ) :
      archPhase σ t (unitTranslate p e).val * primeWeight η W Q (unitTranslate p e) =
        z * shiftedWeight σ η W Q (unitTranslate p e) := by
    rw [archPhase,ite_eq_right (generator_nonzero _),shiftedWeight]
    change ((_ * normOsc t (Ideal.absNorm (primePlace (unitTranslate p e)).asIdeal:ℝ)) * _) = _
    unfold z
    rw [unit_place,norm_arch]
    change ((_ * normOsc t (Ideal.absNorm (Ideal.span {p.val}):ℝ)) * _) = _
    ring
  simp_rw [he]
  rw [tsum_mul_left]
  refine ((shifted_expansion μ σ hτ W hW hQ h p).mul_left z).congr_fun fun ν => ?_
  unfold rayMode normMode z
  ring

end SarnakK.Hecke