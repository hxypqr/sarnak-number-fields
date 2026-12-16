module

public import SarnakK.CharBridgeCancelLog

/-! # Identifying the exact normalized first prime factor -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem firstFactor_prime (A : BallSupply K) {d u : ℕ}
    (hu : max 1 (2*Real.log ((2:ℝ)^dK)) ≤ Real.log (((2:ℝ)^u)^dK))
    (η : MulChar (labelRing K d) ℂ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) :
    firstFactor A (stripBump A u) u η σ t =
      (∑' p : PrimeElement K, archPhase σ t p.val * Hecke.primeWeight η (stripTest A u) (2^u) p) /
        ((smoothMass A (stripBump A u) u * ((2:ℝ)^u)^dK : ℝ) : ℂ) := by
  let X := A.T (2^u)
  let f (q : ↥X) : PrimeElement K := ⟨q.val,(A.bounds _ _ q.property).1⟩
  have hf : Function.Injective f := fun _ _ h => Subtype.ext (congrArg (fun p : PrimeElement K => p.val) h)
  let g (p : PrimeElement K) := archPhase σ t p.val * Hecke.primeWeight η (stripTest A u) (2^u) p
  have hs : Function.support g ⊆ Set.range f := by
    intro p hp
    have h : stripTest A u (((2:ℝ)^u)⁻¹ • arch K p.val) ≠ 0 := by
      intro h0
      exact hp (by unfold g; rw [Hecke.primeWeight,h0,mul_zero,mul_zero])
    have hp' : p.val ∈ X := by
      apply (A.full _ _).mpr
      refine ⟨by positivity,p.property,?_⟩
      rw [Nat.cast_pow,Nat.cast_ofNat]
      exact stripTest_ball A u h
    exact ⟨⟨p.val,hp'⟩,rfl⟩
  change (∑ q ∈ X, firstAtom A _ u η σ t q) = (∑' p, g p) / _
  rw [← hf.tsum_eq hs,tsum_fintype,Finset.sum_div,← Finset.sum_attach]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [firstAtom,Nat.cast_pow,Nat.cast_ofNat,← logWeight_eq A hu q.property]
  change _ = archPhase σ t q.val * ((Real.log (Ideal.absNorm (Ideal.span {q.val}) : ℝ) : ℂ)
    * η (reduceLabel K d q.val) * stripTest A u (((2:ℝ)^u)⁻¹ • arch K q.val)) / _
  ring

end SarnakK.PrimeTransfer