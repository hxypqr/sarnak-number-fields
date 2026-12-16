module

public import SarnakK.CharBridgeFinite
public import SarnakK.CharBridgeCharacters

/-! # A finite smoothing inequality on a marked dyadic window -/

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

namespace ArchPeriod.Smear
variable {R : ArchPeriod K} [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    {μ : Measure R.Torus} [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [μ.WeaklyRegular]
    {r M δ B E C ξ : ℝ} {σ : ↥(normOne K) →ₜ* Circle} {t : ℝ}

set_option maxHeartbeats 1800000 in
theorem smoothed (s : R.Smear μ r M)
    (hr : 0 < r) (hr' : r ≤ 1/2) (hL : 0 < L) (hX : 0 < X)
    (hY : Y = X / ((2^u:ℕ):ℝ)) (hR : (2*(2*(4*L))*4)^2 < Real.exp R.step)
    (hsep : 6*(2*(4*L))*Y*r < 1) (hmove : 6*(2*(2*(4*L)))*X*r ≤ ξ)
    (hF : EigenResidue η F) (hd : 0 < d) (hs : d ≤ 2^i)
    (hp : P ⊆ A.T (2^i)) (hi : i < u) (hm : 0 < smoothMass A w u)
    (c : LowerCutoff K (4*L))
    (h₁ : PrimeDecay A w i u δ B) (h₂ : SignedDecay P j c i Y E)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hE : 0 ≤ E)
    (hB : 5/4*(8*δ*M*(r⁻¹)^(dK+1)) ≤ B) (hα : NearChar (polarChar σ t) δ (1/2))
    (U : Finset (R.Torus →ₜ* Circle))
    (hU : ∀ χ, χ ∈ U ↔ NearChar (R.shift (polarChar σ t) χ) (8/2^i) (1/4))
    (Z : 𝓞 K → ℂ) (e : 𝓞 K → ℝ)
    (hZ : ∀ n ∉ annulus K (2*L) X, Z n = 0)
    (hC : 0 ≤ C) (hz : ∀ n, ‖Z n‖ ≤ C)
    (he : ∀ n, 0 ≤ e n)
    (ho : ∀ x y, ‖arch K y - arch K x‖ ≤ ξ → ‖Z y - Z x‖ ≤ e x) :
    ‖∑ n ∈ annulus K (2*L) X,
      (level P (smoothMark A w u) j n * archPhase σ t n) * F n * Z n‖ / X^dK ≤
    C * Real.sqrt (B^2 * (((∑ m ∈ annulus K (2*(4*L)) Y, ‖orderedMass P j m‖^2) /
      (Y^dK)^2) * (M*(r⁻¹)^dK)) + U.card * (5/4*E)^2) +
    (∑ n ∈ annulus K (2*(2*(4*L))) X, ‖level P (smoothMark A w u) j n‖ * e n) / X^dK := by
  have hy : 0 < Y := by rw [hY]; positivity
  have hl : 0 < 2*(4*L) := by positivity
  have hR' : (2*(4*L)*4)^2 < Real.exp R.step := lt_trans
    (pow_lt_pow_left₀ (by linarith : 2*(4*L)*4 < 2*(2*(4*L))*4) (by positivity) (by decide)) hR
  rw [moving_sum hL hX hY hF hd hs hp hi hm j σ t c Z hZ]
  have hh := double_test μ (annulus K (2*(4*L)) Y) R.point (secondAtom P j F σ t c.W Y)
    (A.T (2^u)) R.point (firstAtom A w u η σ t) R.separates s.k s.one
    (s.separated hl hy hR' hr hr' hsep) B E U
    (fun χ hχ => ArchPeriod.inside h₂ hy hF hd hs χ ((hU χ).mp hχ))
    (fun χ hχ => s.outside h₁ hδ hδ' hB hα hm hi hd hs η χ (mt (hU χ).mpr hχ))
    (fun m q => Z (m*q)) (fun m q => e (m*q)) hC (fun _ _ _ _ => hz _)
    (fun m hm' q hq n hn p hp' hh => by
      rw [norm_sub_rev]
      exact ho _ _ ((norm_sub_rev _ _).trans_le
        ((s.products hl hX hY hR hr' hm' hq hn hp' hh).trans hmove)))
  refine hh.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hC)
    (product_abs_bound (by positivity) hX hY hp hi hm hd hs hF j σ t c e he))
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  · exact mul_le_mul (lower_energy hy hF P j σ t c) s.energy
      (integral_nonneg fun _ => sq_nonneg _) (by positivity)
  · exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (norm_firstAtom_sum A w hm η σ t hi hd hs) hE) 2

end ArchPeriod.Smear
end SarnakK.PrimeTransfer
