module

public import SarnakK.CharBridgePair

/-!
# Local identification of the product measure

For tests supported in the upper annulus the lower cutoff is identically
one on every contributing quotient. The equality is exact with the
chosen normalization by the smooth reciprocal mass.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {d i u : ℕ}
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 1400000 in
theorem pairedSum_local {A : BallSupply K} {P : Finset (𝓞 K)}
    {w : ContDiffBump (1 : V)} {η : MulChar (labelRing K d) ℂ} {F : 𝓞 K → ℂ}
    (hF : EigenResidue η F) (hd : 0 < d) (hs : d ≤ 2^i)
    (hp : P ⊆ A.T (2^i)) (hi : i < u) (hm : 0 < smoothMass A w u)
    (j : ℕ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ)
    {L X : ℝ} (hL : 0 < L) (hX : 0 < X) (W : C(V, ℂ))
    (hW : ∀ m ∈ annulus K (4*L) (X/((2^u:ℕ):ℝ)),
      W ((X/((2^u:ℕ):ℝ))⁻¹ • arch K m) = 1)
    (Z : 𝓞 K → ℂ) (hZ : ∀ n ∉ annulus K (2*L) X, Z n = 0) :
    (∑ n ∈ annulus K (2*L) X,
      level P (smoothMark A w u) j n * (F n * archPhase σ t n * Z n)) / ((X^dK:ℝ):ℂ) =
      pairedSum A w u η P j F σ t W (X/((2^u:ℕ):ℝ)) Z := by
  let R := ((2^u:ℕ):ℝ)
  let Y := X/R
  let S := annulus K (4*L) Y
  have hn : (smoothMass A w u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hx : ((X^dK:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hX _).ne'
  have hz (n : 𝓞 K) (hn' : n ∉ annulus K (2*L) X) :
      F n * archPhase σ t n * Z n = 0 := by rw [hZ n hn',mul_zero]
  have ho := smoothMark_open hL hp hi.ne j hm hz
  have hout (m : 𝓞 K) (hm' : m ∉ S) : secondAtom P j F σ t W Y m *
      (∑ q ∈ A.T (2^u), firstAtom A w u η σ t q * Z (q*m)) = 0 := by
    suffices h : (∑ q ∈ A.T (2^u), firstAtom A w u η σ t q * Z (q*m)) = 0 by rw [h,mul_zero]
    apply Finset.sum_eq_zero
    intro q hq
    have ha : q*m ∉ annulus K (2*L) X := fun h =>
      hm' (dyadic_mem_annulus_of_mul (by positivity) hL (A.scaled _ q hq) h)
    rw [hZ _ ha,mul_zero]
  rw [pairedSum,tsum_eq_sum hout,div_eq_iff hx]
  apply mul_left_cancel₀ hn
  rw [ho,neg_mul,mul_neg,Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun m hm' => ?_)
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun q hq => ?_)
  by_cases h0 : m = 0
  · simp [h0,secondAtom,phaseWeight]
  have hq' := (prime_sign (A.bounds _ q hq).1).1
  have hc := hF.mul q m hq' h0 (large_label_unit hq hi hd hs)
  rw [secondAtom,phaseWeight,firstAtom,hW m hm',mul_one,hc,archPhase_mul,orderedMass_norm_cast]
  have hr : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by unfold R; positivity)
  have hx' : (X : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hX.ne'
  unfold Y R
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_div,div_pow]
  unfold R at hr
  field_simp

end SarnakK.PrimeTransfer
