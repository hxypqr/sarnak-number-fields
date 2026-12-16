module

public import SarnakK.CharBridgeFamilyProfile
public import SarnakK.CharBridgeFirstPrime
public import SarnakK.CharBridgeBroad

/-! # A uniform high-frequency estimate for the actual normalized prime factor -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open Filter

theorem stripTest_profile (A : BallSupply K) {N : ℝ} (hN : 1 ≤ N) :
    ∃ L : ℝ, 0 ≤ L ∧ ∃ m : ℕ, ∀ u : ℕ, PrimeProfile (stripTest A u)
      (stripTest_compact A u) N (L*((u:ℝ)+1)^m) := by
  have hr : 0 < ((2:ℝ)⁻¹)^dK := by positivity
  have hs := fun z (hz : z ∈ mixedBand K 2) => mixedBand_norm (by norm_num : (0:ℝ) < 2) hz
  have h : ProfileFamily (stripTest A) (mixedBand K 2) :=
    ⟨logBlend_smooth A,isCompact_mixedBand K 2,fun z hz => (hr.trans_le (hs z hz).1).ne',
      fun u _ hz => stripTest_band A u hz⟩
  exact h.profile hN hr hs

set_option maxHeartbeats 1200000 in
theorem firstFactor_bound (hK : Hypothesis K) (hc : NormAlternative K) (hg : BroadGrowth K)
    (A : BallSupply K) :
    ∃ a U C C₀ N L : ℝ, ∃ m : ℕ, 0 ≤ a ∧ 0 ≤ U ∧ 0 ≤ C ∧ 0 ≤ C₀ ∧ 1 ≤ N ∧ 0 ≤ L ∧
    ∀ᶠ u : ℕ in atTop, 0 < smoothMass A (stripBump A u) u →
      ∀ d : ℕ, 0 < d → (d:ℝ)^dK < ((2:ℝ)⁻¹)^dK * ((2:ℝ)^u)^dK →
      ∀ η : MulChar (labelRing K d) ℂ, ∀ σ : ↥(normOne K) →ₜ* Circle, ∀ t : ℝ,
      ∀ δ P : ℝ, 0 < δ → δ ≤ 1 → 0 < P → NearChar (polarChar σ t) δ 1 →
      ¬ NearChar (polarChar σ t) (8/P) (1/4) →
      ‖firstFactor A (stripBump A u) u η σ t‖ ≤
        (modeBudget a U (3/4) (2*d) (1024*N*δ⁻¹) C (((2:ℝ)^u)^dK)
          (2^dK) (L*((u:ℝ)+1)^m) C₀ +
        2*C₀*(((2:ℝ)^u)^dK*(L*((u:ℝ)+1)^m)*(resonanceCost K N)^2/P^2)) /
        (smoothMass A (stripBump A u) u * ((2:ℝ)^u)^dK) := by
  obtain ⟨C,hC,h⟩ := hg
  obtain ⟨a,U,C₀,D₀,N,ha,hU,hC₀,hD,hN,h'⟩ := high_angular hK hc
    (by positivity : 0 < ((2:ℝ)⁻¹)^dK) (by positivity : 0 < (2:ℝ)^dK)
  obtain ⟨L,hL,m,hl⟩ := stripTest_profile A hN
  have hD' := zero_lt_one.trans_le hD
  refine ⟨a,U,C,C₀,N,D₀*L,m,ha,hU,hC,hC₀,hN,by positivity,?_⟩
  filter_upwards [logScale_large dK Module.finrank_pos] with u hu
  intro hm d hd hcut η σ t δ P hδ hδ' hP hnear hhigh
  obtain ⟨τ,χ,D,hτ,hχ,hfit⟩ := h' hd η σ t
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hT : 1 ≤ 1024*N*δ⁻¹ :=
    one_le_mul_of_one_le_of_one_le (by linarith) ((one_le_inv₀ hδ).mpr hδ')
  have hb := hfit (by linarith : 1 ≤ 2*(d:ℝ)) hT hC (one_le_pow₀ (by norm_num)) hP hcut
    (fun ν ψ => h.polar hd hN hδ hδ' hτ hnear (D ν ψ) (hχ ν ψ)) hhigh
    (stripTest A u) (stripTest_compact A u) ((logBlend_smooth A).smooth u)
    (fun _ hz => mixedBand_norm (by norm_num : (0:ℝ) < 2) (stripTest_band A u hz))
    _ (by positivity) (hl u)
  rw [firstFactor_prime A hu,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_assoc D₀ L]
  exact div_le_div_of_nonneg_right hb (by positivity)

end SarnakK.PrimeTransfer