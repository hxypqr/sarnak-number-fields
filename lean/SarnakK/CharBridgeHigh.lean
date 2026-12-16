module

public import SarnakK.CharBridgeFirstBound
public import SarnakK.CharBridgeWindowPrice
public import SarnakK.CharBridgeStripRoom
public import SarnakK.CharBridgeConvexity
public import SarnakK.CharBridgeBroadLow

/-! # Eliminating the full high-frequency prime-region assumption -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter

private theorem normalize_high {P X W M : ℝ} (hP : 0 < P) (hX : 0 < X)
    (hM : 0 < M) (hW : W ≤ M*P) : W*(X/P^2)/(M*X) ≤ P⁻¹ := by
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hW (by positivity))
    (by positivity)) ?_
  exact le_of_eq (by field_simp)

set_option maxHeartbeats 1500000 in
theorem high_prime_region (hK : Hypothesis K) (hc : NormAlternative K) (hg : BroadGrowth K)
    {A : BallSupply K} (ha : ThinBall A) {a b B J R : ℕ} (hb : 32 ≤ b) :
    HighPrimeRegion A a b B J R := by
  obtain ⟨c,U,C,C₀,N,L,m,hc',hU,hC,hC₀,hN,hL,hmain⟩ := firstFactor_bound hK hc hg A
  let D := highPrice c U C C₀ (2^dK) L (resonanceCost K N) ((R+dK+4+2:ℕ):ℝ)
  have hD : 0 ≤ D := by unfold D highPrice; positivity
  have hb' : 1 < b := by omega
  have hlarge := window_late a b B J hb' (p:=fun _ => True) (Eventually.of_forall (fun _ => trivial)) hmain
  filter_upwards [hlarge,strip_room ha a b B J m hb' hD,
    eventually_ge_atTop (2048*N),Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4:ℝ))]
    with X hl hs hx h₄
  intro i u H hw d hd hd' η σ t hnear hhigh
  obtain ⟨hm,hW⟩ := hs hw
  have hX : 1 ≤ X := by linarith
  have hX' := zero_lt_one.trans_le hX
  have hδ : 0 < testRadius dK R X := by unfold testRadius; positivity
  have hδ' : testRadius dK R X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hX)
  obtain ⟨hcut,hprice⟩ := window_price (R := R) (Module.finrank_pos : 0 < dK)
    hb hN hx h₄ hw hd hd' hc' hU hC hC₀ hL (resonanceCost K N) m
  have ht := (hl hw).2 hm d hd hcut η σ t _ _ hδ hδ' (by positivity : 0 < (2:ℝ)^i)
    hnear hhigh
  exact ht.trans ((div_le_div_of_nonneg_right hprice (by positivity)).trans
    (normalize_high (by positivity) (by positivity) hm hW))

theorem arch_input_of_conductor (hK : Hypothesis K) (hc : NormAlternative K)
    (hg : ConductorEstimate K) (e : Coordinates K)
    {A : BallSupply K} (ha : ThinBall A) {a b B J R : ℕ} {L : ℝ} (hL : 1 < L)
    (hb : 32 ≤ b) : ArchInput A a b B J L R :=
  arch_input hK hg.broad.low e ha hL (by omega) (high_prime_region hK hc hg.broad ha hb)

end SarnakK.PrimeTransfer