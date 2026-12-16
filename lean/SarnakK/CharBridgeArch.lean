module

public import SarnakK.CharBridgeMoving
public import SarnakK.CharBridgeConductor
public import SarnakK.RaisingBridgeGraphRate

/-! # Elimination of a common Archimedean character in an actual marked window -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open MeasureTheory Filter

/-- Uniform cancellation of the prime factor between the two frequency scales. -/
def HighPrimeRegion (A : BallSupply K) (a b B J R : ℕ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
    PrimeDecay A (stripBump A u) i u (testRadius dK R X) ((2:ℝ)^i)⁻¹

theorem smooth_window_mass {A : BallSupply K} (ha : ThinBall A)
    (a b B J : ℕ) (hb : 1 < b) :
    ∀ᶠ X : ℝ in atTop, ∀ {i u H : ℕ}, MarkedWindow a b B J i u H X →
      0 < smoothMass A (stripBump A u) u ∧
        realMass (A.T (2^u)) ≤ 2*smoothMass A (stripBump A u) u := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp ha.enough
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((2:ℝ)^n))]
    with X hx
  intro i u H hw
  have h : 1 ≤ Real.log X := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hx
  have hh := hx.trans ((le_self_pow₀ h (by omega : b ≠ 0)).trans hw.large_lower)
  have hu : n ≤ u := (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hh
  exact ⟨(hn u hu).1,(hn u hu).2.1⟩

set_option maxHeartbeats 2400000 in
theorem arch_input (hK : Hypothesis K) (hg : LowConductor K) (e : Coordinates K)
    {A : BallSupply K} (ha : ThinBall A) {a b B J R : ℕ} {L : ℝ} (hL : 1 < L)
    (hb : 1 < b) (hp : HighPrimeRegion A a b B J R) : ArchInput A a b B J L R := by
  have hl := zero_lt_one.trans hL
  let T := (2*(2*(4*L))*4)^2 + 2
  have ht : 1 < T := by unfold T; nlinarith [sq_nonneg (2*(2*(4*L))*4)]
  let Q : ArchPeriod K := ⟨Real.log T,Real.log_pos ht⟩
  have hQ : (2*(2*(4*L))*4)^2 < Real.exp Q.step := by
    change _ < Real.exp (Real.log T)
    rw [Real.exp_log (zero_lt_one.trans ht)]
    unfold T
    linarith
  let : MeasurableSpace Q.Torus := borel _
  let : BorelSpace Q.Torus := ⟨rfl⟩
  let μ : Measure Q.Torus := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Q.Torus))⟩
  let : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  obtain ⟨M,hM,hs⟩ := Q.smears μ
  obtain ⟨G,hG,hc⟩ := Q.shifted_count μ
  obtain ⟨N₂,N₁,N₀,h₂,h₁,h₀,hm⟩ := mark_moments e hL B J
  obtain ⟨c⟩ := lowerCutoff_exists K (by positivity : 0 < 4*L)
  have hdec := marked_signed_decay hK hg (by positivity) c B J
  have hr := range_tail (Module.finrank_pos : 0 < dK) hl hM a b B J R hb
  refine ⟨1,by decide,smoothingBudget dK L M G N₂ N₁ N₀,smoothingBudget_pos h₁,?_⟩
  unfold HighPrimeRegion at hp
  filter_upwards [hp,hdec,hm,hr,smooth_window_mass ha a b B J hb] with X hpr hsg hmo hw hma
  intro i u H hwin P hp' hm' α hα D hD C hC
  have hP : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hm'
    norm_num [realMass] at hm'
  have h := hw hwin
  obtain ⟨hm₁,hm₂⟩ := hma hwin
  obtain ⟨σ,t,hst,rfl⟩ := hα.polar h.positive h.radius_half h.common
  have hpos : 0 < 8/(2:ℝ)^i := by positivity
  have hu : 8/(2:ℝ)^i ≤ 1 := (div_le_one (by positivity)).mpr h.small
  obtain ⟨U,hU,hu'⟩ := hc _ hpos hu (polarChar σ t)
  let Y := X / ((2^u:ℕ):ℝ)
  have hy : 1 ≤ Y := h.side
  have hr₁ : 0 < smoothRadius L Y := by unfold smoothRadius; positivity
  have hr₂ : smoothRadius L Y ≤ 1 := by
    unfold smoothRadius
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by linarith) hy)
  obtain ⟨s⟩ := hs _ hr₁ hr₂
  rw [pow_one] at hD
  exact ArchPeriod.moving_bound hL hM hG h₂ h₁ h₀ h rfl hQ s hp' hm₁
    (hmo hb hwin A P hp' hP _ hm₁ hm₂) c (hpr hwin)
    (hsg hwin h.small h.log A P hp' hP) hst U hU hu' hD hC

end SarnakK.PrimeTransfer
