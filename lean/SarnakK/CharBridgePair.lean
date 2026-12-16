module

public import SarnakK.CharBridgeAtoms

/-! # The multiplicative Fourier identity for the marked atomic measure -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

theorem archPhase_add (σ τ : ↥(normOne K) →ₜ* Circle) (t v : ℝ) (x : 𝓞 K) :
    archPhase (σ * τ) (t+v) x = archPhase σ t x * archPhase τ v x := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : ((Ideal.absNorm (Ideal.span {x}) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (elemNorm_pos hx).ne'
  simp only [archPhase,ite_eq_right hx,ContinuousMonoidHom.mul_apply,Circle.coe_mul,
    normOsc,Complex.ofReal_add,add_mul,Complex.cpow_add _ _ hn]
  ring

end SarnakK.Hecke

namespace SarnakK.PrimeTransfer
open NumberField Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {d : ℕ}
local notation "V" => mixedEmbedding.mixedSpace K

def pairedSum (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ)
    (η : MulChar (labelRing K d) ℂ) (P : Finset (𝓞 K)) (j : ℕ) (F : 𝓞 K → ℂ)
    (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (W : C(V, ℂ)) (Y : ℝ) (Z : 𝓞 K → ℂ) :=
  -(∑' m, secondAtom P j F σ t W Y m *
    ∑ q ∈ A.T (2^u), firstAtom A w u η σ t q * Z (q*m))

theorem pairedSum_frequency (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ)
    (η : MulChar (labelRing K d) ℂ) (P : Finset (𝓞 K)) (j : ℕ) (F : 𝓞 K → ℂ)
    (σ τ : ↥(normOne K) →ₜ* Circle) (t v : ℝ) (W : C(V, ℂ)) (Y : ℝ) :
    pairedSum A w u η P j F σ t W Y (archPhase τ v) =
      -(firstFactor A w u η (σ*τ) (t+v) * secondFactor P j F (σ*τ) (t+v) W Y) := by
  rw [pairedSum,← secondAtom_sum,← tsum_mul_left]
  congr 1
  refine tsum_congr fun m => ?_
  rw [firstFactor,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [secondAtom,phaseWeight,firstAtom,archPhase_add,archPhase_mul]
  ring

theorem pairedSum_finite (A : BallSupply K) (w : ContDiffBump (1 : V)) (u : ℕ)
    (η : MulChar (labelRing K d) ℂ) (P : Finset (𝓞 K)) (j : ℕ) (F : 𝓞 K → ℂ)
    (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (W : C(V, ℂ)) (Y : ℝ) (Z : 𝓞 K → ℂ)
    (S : Finset (𝓞 K)) (hs : ∀ m ∉ S, W (Y⁻¹ • arch K m) = 0) :
    pairedSum A w u η P j F σ t W Y Z =
      -(∑ m ∈ S, secondAtom P j F σ t W Y m *
        ∑ q ∈ A.T (2^u), firstAtom A w u η σ t q * Z (q*m)) := by
  rw [pairedSum]
  congr 1
  refine tsum_eq_sum (fun m hm => ?_)
  rw [secondAtom,phaseWeight,hs m hm,mul_zero,mul_zero,zero_div,zero_mul]

end SarnakK.PrimeTransfer
