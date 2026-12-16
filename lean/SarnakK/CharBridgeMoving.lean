module

public import SarnakK.CharBridgeTail
public import SarnakK.CharBridgeCommon
public import SarnakK.CharBridgeMoments
public import SarnakK.CharBridgeLayer
public import SarnakK.CharBridgeGain

/-! # The pointwise Archimedean elimination estimate -/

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

def smoothingBudget (d : ℕ) (L M G N₂ N₁ N₀ : ℝ) :=
  Real.sqrt (N₂*M*(96*L)^d + G*(5/4)^2) + (Real.sqrt N₀ + 2)*Real.sqrt N₁

theorem smoothingBudget_pos {M G N₂ N₁ N₀ : ℝ} (h₁ : 0 < N₁) :
    0 < smoothingBudget d L M G N₂ N₁ N₀ := by
  unfold smoothingBudget
  positivity

namespace ArchPeriod
variable {R : ArchPeriod K} [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    {μ : Measure R.Torus} [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [μ.WeaklyRegular]
    {M G N₂ N₁ N₀ C : ℝ} {D H J r : ℕ}
    {σ : ↥(normOne K) →ₜ* Circle} {t : ℝ}

set_option maxHeartbeats 2400000 in
theorem moving_bound
    (hL : 1 < L) (hM : 0 < M) (hG : 0 < G)
    (h₂ : 0 < N₂) (h₁ : 0 < N₁) (h₀ : 0 < N₀)
    (hr : WindowRanges dK r i u H L X M)
    (hY : Y = X / ((2^u:ℕ):ℝ)) (hR : (2*(2*(4*L))*4)^2 < Real.exp R.step)
    (s : R.Smear μ (smoothRadius L Y) M)
    (hp : P ⊆ A.T (2^i)) (hm : 0 < smoothMass A w u)
    (hmo : MarkMoments A w P J u L X Y N₂ N₁ N₀)
    (c : LowerCutoff K (4*L))
    (hpr : PrimeDecay A w i u (testRadius dK r X) ((2:ℝ)^i)⁻¹)
    (hsg : SignedDecay P J c i Y (X^(-(dK:ℝ)/64)))
    (hα : NearChar (polarChar σ t) (testRadius dK r X) (1/2))
    (U : Finset (R.Torus →ₜ* Circle))
    (hc : (U.card:ℝ) ≤ G*((8/2^i)⁻¹)^dK)
    (hU : ∀ χ, χ ∈ U ↔ NearChar (R.shift (polarChar σ t) χ) (8/2^i) (1/4))
    (hD : D ≤ 2^i) (hC : 1 ≤ C) :
    MovingEstimate (fun n => level P (smoothMark A w u) J n * archPhase σ t n)
      L X H C D ((2:ℝ)^i)⁻¹
      (movingLoss A P J i u H D (smoothingBudget dK L M G N₂ N₁ N₀) C X) := by
  intro d hd hd' η F hF Z hZ
  have hX := hr.positive
  have hyy : 1 ≤ Y := by rw [hY]; exact hr.side
  have hy := zero_lt_one.trans_le hyy
  have hl := zero_lt_one.trans hL
  have hq : ((2^u:ℕ):ℝ)*Y = X := by rw [hY,mul_div_cancel₀ _ (by positivity)]
  obtain ⟨hs,hs',hsep,hmove⟩ := smooth_geometry hyy hL hq hr.displacement
  obtain ⟨E,hE,he⟩ := hZ.layer (zero_le_one.trans hC) (Nat.cast_nonneg _) (by positivity)
  have ht : 5/4*(8*testRadius dK r X*M*((smoothRadius L Y)⁻¹)^(dK+1)) ≤
      ((2:ℝ)^i)⁻¹ := by rw [hY]; exact hr.tail
  have h := s.smoothed hs hs' hl hX hY hR hsep hmove hF hd (hd'.trans hD)
    hp hr.order hm c hpr hsg hr.radius_pos hr.radius_half (by positivity) ht hα U hU
    Z _ hZ.support (zero_le_one.trans hC) hZ.unit
    (layerCost_nonneg (zero_le_one.trans hC) (Nat.cast_nonneg _) (by positivity)) he
  have hw := one_le_markSecond A P J u
  have hw' := zero_le_one.trans hw
  have hg := gain_bound (by positivity) hw hG.le hy
    (by positivity : 0 < 96*L) hM.le h₂.le hC hc hr.gain
    (show (smoothRadius L Y)⁻¹ = 96*L*Y from inv_inv _) hmo.lower
  have hb := layerCost_bound _ E (level P (smoothMark A w u) J) h₀.le h₁.le hw'
    (pow_pos hX _) hC (Nat.cast_nonneg D) (by positivity) (Nat.cast_nonneg H)
    hmo.sites hE hmo.upper
  unfold movingLoss smoothingBudget
  exact (div_le_iff₀ (pow_pos hX dK)).mp (combine_gain (by positivity) (by positivity)
    (by positivity) (Nat.cast_nonneg D) hw' (Real.sqrt_nonneg _) h hg hb)

end ArchPeriod
end SarnakK.PrimeTransfer
