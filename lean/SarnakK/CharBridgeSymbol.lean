module

public import SarnakK.CharBridgeClose
public import SarnakK.CharBridgeShifted
public import SarnakK.CharBridgeCutoff

/-! # Exact projected character sums for both marked factors -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open CompactFourier
open scoped ComplexConjugate

namespace ArchPeriod
variable (R : ArchPeriod K)
variable {σ τ : ↥(normOne K) →ₜ* Circle} {χ : R.Torus →ₜ* Circle} {t v : ℝ}

theorem shift_eval (h : R.shift (polarChar σ t) χ = polarChar τ v) (x : 𝓞 K) :
    archPhase σ t x * conj (χ (R.point x):ℂ) = archPhase τ v x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [← polarChar_eval σ t hx,← polarChar_eval τ v hx,← h]
  change _ = ((polarChar σ t (embedUnit x) / χ (R.point x) : Circle):ℂ)
  rw [div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj]

theorem symbol_first {d : ℕ} (h : R.shift (polarChar σ t) χ = polarChar τ v)
    (A : BallSupply K) (w : ContDiffBump (1:V)) (u : ℕ) (η : MulChar (labelRing K d) ℂ) :
    symbol (A.T (2^u)) R.point (firstAtom A w u η σ t) χ = firstFactor A w u η τ v := by
  rw [symbol,firstFactor]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [firstAtom,firstAtom,← R.shift_eval h]
  ring

theorem symbol_second {B Y : ℝ} (hY : 0 < Y) (h : R.shift (polarChar σ t) χ = polarChar τ v)
    (P : Finset (𝓞 K)) (j : ℕ) (F : 𝓞 K → ℂ) (c : LowerCutoff K B) :
    symbol (annulus K (2*B) Y) R.point (secondAtom P j F σ t c.W Y) χ =
      secondFactor P j F τ v c.W Y := by
  have ho (m : 𝓞 K) (hm : m ∉ annulus K (2*B) Y) :
      secondAtom P j F τ v c.W Y m = 0 := by
    rw [secondAtom,phaseWeight,c.zero hY m hm,mul_zero,mul_zero,zero_div]
  rw [symbol,← secondAtom_sum,tsum_eq_sum ho]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [secondAtom,secondAtom,phaseWeight,phaseWeight,← R.shift_eval h]
  ring

end ArchPeriod
end SarnakK.PrimeTransfer
