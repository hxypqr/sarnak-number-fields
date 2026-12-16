module

public import SarnakK.EdgeWindowSum
public import SarnakK.EdgeEnvelope
public import SarnakK.CharBridgeAllAngular
public import SarnakK.CharBridgeBroad

/-!
# A uniform integrable main term for enlarged prime sums at every modulus
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

open ColourMatrix
variable {I : Type} [Fintype I] {Z P : Finset (𝓞 K)}
    {E : Finset ((↥Z × ↥P) × (↥Z × ↥P))}
    {r A Y N C W e : ℝ}

open scoped ContDiff

def edgeError (a u c B C L N : ℝ) (d b Q : ℕ) (δ : ℝ) : ℝ :=
  (modeBudget a u (3/4) (2*b) (1024*N*δ⁻¹) C ((Q:ℝ)^d) (2^d) (B*L) c +
    2*c*(B*L)*((d:ℝ)*Real.log b))/(Q:ℝ)^d

include μ in
set_option maxHeartbeats 2400000 in
theorem main_estimate (H : Hypothesis K) (hc : NormAlternative K)
    (hg : BroadGrowth K) (U : BallSupply K) :
    ∃ a u c B C L N : ℝ, 0 ≤ a ∧ 0 ≤ u ∧ 0 ≤ c ∧ 1 ≤ B ∧ 0 ≤ C ∧ 0 ≤ L ∧ 1 ≤ N ∧
      ∃ M : (R.Torus →ₜ* Circle) → ℝ, (∀ ξ, 0 ≤ M ξ) ∧
      Summable (fun ξ => 2*M ξ^2) ∧
      ∀ {b Q : ℕ}, 0 < b → 0 < Q → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∀ η : MulChar (labelRing K b) ℂ, ∀ ξ : R.Torus →ₜ* Circle,
      R.Quiet δ ξ → ∀ (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ),
      ξ.comp R.project = polarChar σ t →
      ‖edgeCharacter U η Q σ t‖ ≤ (if η = 1 then M ξ else 0) +
        edgeError a u c B C L N dK b Q δ := by
  obtain ⟨C,hC,hg⟩ := hg
  have hr : 0 < (2:ℝ)⁻¹^dK := by positivity
  have hR : 0 < (2:ℝ)^dK := by positivity
  obtain ⟨a,u,c,B,N,ha,hu,hc',hB,hN,h⟩ := main_angular_all H hc hr hR
  have hb := zero_lt_one.trans_le hB
  have hn := zero_lt_one.trans_le hN
  have hw (z) (hz : edgeTest U z ≠ 0) := mixedBand_norm (by norm_num) (edgeTest_band U hz)
  obtain ⟨L,hL,hp⟩ := uniform_profile hN (edgeTest U) (edgeTest_compact U)
    (edgeTest_smooth U) hr hw (diffOrder K)
  obtain ⟨M,hM,hm,hm'⟩ := R.polar_envelope μ (by positivity : 0 < 81*N)
    (by positivity : 0 ≤ B*L)
  refine ⟨a,u,c,B,C,L,N,ha,hu,hc',hB,hC,hL,hN,M,hM,hm,?_⟩
  intro b Q hd hQ δ hδ hδ' η ξ hξ σ t ht
  have hnear : NearChar (polarChar σ t) δ 1 := by
    rw [← ht]
    intro x hx
    exact (hξ _ ⟨x,hx,rfl⟩).trans (by norm_num)
  obtain ⟨τ,χ,D,hτ,hχ,hbound⟩ := h hd η σ t
  have hb' : 1 ≤ 2*(b:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*b)
  have hn' : 1 ≤ 1024*N*δ⁻¹ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hN) ((one_le_inv₀ hδ).mpr hδ')
  obtain ⟨z,hz,he⟩ := hbound hb' hn' hC (Nat.one_le_cast.mpr hQ)
    (fun i ψ => hg.polar hd hN hδ hδ' hτ hnear (D i ψ) (hχ i ψ))
    (edgeTest U) (edgeTest_compact U) (edgeTest_smooth U) hw L hL hp
  have hq : 0 < (Q:ℝ)^dK := by positivity
  have hmain : ‖z‖ / (Q:ℝ)^dK ≤ if η = 1 then M ξ else 0 := by
    by_cases heq : z = 0
    · rw [heq,norm_zero,zero_div]
      exact ite_nonneg (hM _) le_rfl
    obtain ⟨hu',n,hσ,hz'⟩ := hz heq
    rw [ite_eq_left hu']
    refine (div_le_div_of_nonneg_right hz' hq.le).trans ?_
    refine le_trans (le_of_eq ?_) (hm' ξ σ t n ht hσ)
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
  rw [edgeCharacter_value U hQ,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  unfold edgeError
  refine le_trans ?_ (add_le_add hmain (div_le_div_of_nonneg_right he hq.le))
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hq.le
  rw [add_comm]
  exact le_trans (le_of_eq (congrArg norm (sub_add_cancel _ z).symm)) (norm_add_le _ _)

end SarnakK.PrimeTransfer.ArchPeriod
