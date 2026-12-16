module

public import SarnakK.PhaseHigh
public import SarnakK.EdgeUniform

/-!
# High-frequency cancellation for shifted prime sums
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


open Filter ColourMatrix
omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
set_option maxHeartbeats 2400000 in
theorem prime_far (H : Hypothesis K) (hc : NormAlternative K)
    (hg : BroadGrowth K) (U : BallSupply K) :
    ∃ P : ℝ, 0 ≤ P ∧ ∀ k : ℕ, ∀ᶠ X : ℝ in atTop, ∀ Q : ℕ,
      0 < Q → (Real.log X)^32 ≤ (Q:ℝ) →
      ∀ {δ ρ : ℝ}, 0 < δ → (X^k)⁻¹ ≤ δ → δ ≤ 1/2 → 0 < ρ → ρ ≤ 1/2 →
      ∀ ξ : R.Torus →ₜ* Circle, R.Quiet δ ξ → ¬ R.Quiet ρ ξ →
      ∀ (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ), ξ.comp R.project = polarChar σ t →
        ‖edgeCharacter U (1 : MulChar (labelRing K 1) ℂ) Q σ t‖ ≤ P*ρ + primeError Q := by
  obtain ⟨C,hC,hg⟩ := hg
  have hr : 0 < (2:ℝ)⁻¹^dK := by positivity
  have hR : 0 < (2:ℝ)^dK := by positivity
  obtain ⟨a,u,c,B,N,ha,hu,hc',hB,hN,h⟩ := main_angular_all H hc hr hR
  have hb := zero_lt_one.trans_le hB
  have hn := zero_lt_one.trans_le hN
  have hw (z) (hz : edgeTest U z ≠ 0) := mixedBand_norm (by norm_num) (edgeTest_band U hz)
  obtain ⟨L,hL,hp⟩ := uniform_profile hN (edgeTest U) (edgeTest_compact U)
    (edgeTest_smooth U) hr hw (diffOrder K)

  let P := B*L*(4*(81*N)+8*dK)
  refine ⟨P,by unfold P; positivity,fun k => ?_⟩
  filter_upwards [edgeError_tail ha hu hc' hB hC hL hN
    (Module.finrank_pos : 0 < dK) 0 k] with X hx
  intro Q hQ hq' δ ρ hδ hd' hd'' hρ hρ' ξ hξ hf σ t ht
  have hδ' : δ ≤ 1 := by linarith
  let η := (1 : MulChar (labelRing K 1) ℂ)
  have hd : 0 < (1:ℕ) := by decide
  have hnear : NearChar (polarChar σ t) δ 1 := by
    rw [← ht]
    intro x hx
    exact (hξ _ ⟨x,hx,rfl⟩).trans (by norm_num)
  obtain ⟨τ,χ,D,hτ,hχ,hbound⟩ := h hd η σ t
  have hb' : 1 ≤ 2*((1:ℕ):ℝ) := by norm_num
  have hn' : 1 ≤ 1024*N*δ⁻¹ := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hN) ((one_le_inv₀ hδ).mpr hδ')
  obtain ⟨z,hz,he⟩ := hbound hb' hn' hC (Nat.one_le_cast.mpr hQ)
    (fun i ψ => hg.polar hd hN hδ hδ' hτ hnear (D i ψ) (hχ i ψ))
    (edgeTest U) (edgeTest_compact U) (edgeTest_smooth U) hw L hL hp
  have hq : 0 < (Q:ℝ)^dK := by positivity

  have hmain : ‖z‖ / (Q:ℝ)^dK ≤ P*ρ := by
    by_cases heq : z = 0
    · rw [heq,norm_zero,zero_div]
      unfold P
      positivity
    obtain ⟨_,n,hσ,hz'⟩ := hz heq
    refine (div_le_div_of_nonneg_right hz' hq.le).trans ?_
    refine le_trans (le_of_eq ?_) (R.far_main (by positivity : 0 ≤ B*L)
      (by positivity : 0 < 81*N) ht hσ hρ hρ' hf)
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hq.ne']
  apply le_trans _ (add_le_add le_rfl (hx 1 Q hd (by simp) hq' δ hd' hδ'))
  rw [edgeCharacter_value U hQ,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq]
  unfold edgeError
  refine le_trans ?_ (add_le_add hmain (div_le_div_of_nonneg_right he hq.le))
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ hq.le
  rw [add_comm]
  exact le_trans (le_of_eq (congrArg norm (sub_add_cancel _ z).symm)) (norm_add_le _ _)

end SarnakK.PrimeTransfer.ArchPeriod
