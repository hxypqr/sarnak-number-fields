module

public import SarnakK.CharBridgeMajor
public import SarnakK.CharBridgeSplit

/-! # The marked test as a finite sum and its lower energy -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

variable {d i u j : ℕ} {A : BallSupply K} {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}
  {η : MulChar (labelRing K d) ℂ} {P : Finset (𝓞 K)} {F : 𝓞 K → ℂ}
  {L X Y : ℝ}

open MeasureTheory CompactFourier

theorem lower_energy (hY : 0 < Y) (hF : EigenResidue η F)
    (P : Finset (𝓞 K)) (j : ℕ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ)
    (c : LowerCutoff K L) :
    (∑ m ∈ annulus K (2*L) Y, ‖secondAtom P j F σ t c.W Y m‖^2) ≤
      (∑ m ∈ annulus K (2*L) Y, ‖orderedMass P j m‖^2) / (Y^dK)^2 := by
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (secondAtom_abs hY hF P j σ t c m) _

theorem moving_sum (hL : 0 < L) (hX : 0 < X) (hY : Y = X / ((2^u:ℕ):ℝ))
    (hF : EigenResidue η F) (hd : 0 < d) (hs : d ≤ 2^i)
    (hp : P ⊆ A.T (2^i)) (hi : i < u) (hm : 0 < smoothMass A w u)
    (j : ℕ) (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ)
    (c : LowerCutoff K (4*L)) (Z : 𝓞 K → ℂ)
    (hZ : ∀ n ∉ annulus K (2*L) X, Z n = 0) :
    ‖∑ n ∈ annulus K (2*L) X,
      (level P (smoothMark A w u) j n * archPhase σ t n) * F n * Z n‖ / X^dK =
    ‖∑ m ∈ annulus K (2*(4*L)) Y, secondAtom P j F σ t c.W Y m *
      ∑ q ∈ A.T (2^u), firstAtom A w u η σ t q * Z (m*q)‖ := by
  have hy : 0 < X / ((2^u:ℕ):ℝ) := by positivity
  have he := congrArg norm
    (pairedSum_local hF hd hs hp hi hm j σ t hL hX c.W (c.one hy) Z hZ)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (pow_pos hX _),
    pairedSum,norm_neg,← hY] at he
  have hy' : 0 < Y := by rw [hY]; exact hy
  have h₀ (m : 𝓞 K) (hn : m ∉ annulus K (2*(4*L)) Y) :
      secondAtom P j F σ t c.W Y m *
      (∑ q ∈ A.T (2^u), firstAtom A w u η σ t q * Z (q*m)) = 0 := by
    rw [secondAtom,phaseWeight,c.zero hy' m hn,mul_zero,mul_zero,zero_div,zero_mul]
  rw [tsum_eq_sum h₀] at he
  refine Eq.trans ?_ (he.trans ?_)
  · congr 2
    exact Finset.sum_congr rfl fun _ _ => by ring
  · congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun q _ => by rw [mul_comm m q]

end SarnakK.PrimeTransfer
