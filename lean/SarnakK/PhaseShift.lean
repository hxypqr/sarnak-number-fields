module

public import SarnakK.PhaseBand

/-!
# Uniform cancellation for the modulated amplitudes of all separated frequencies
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


open ColourMatrix Filter

def ShiftBound (U : BallSupply K) (Q : ℕ) (v : C(R.Torus,ℂ)) (δ ρ ε : ℝ) : Prop :=
  ∀ χ : R.Torus →ₜ* Circle, R.Calm δ χ → R.Fast ρ χ →
  ∀ ξ : R.Torus →ₜ* Circle,
    ‖∑ p : ↥(U.T Q), amp μ v (fun i : ↥(U.T Q) => R.point i.val)
      (fun i => (edgeAtom U Q i.val:ℂ) * (χ (R.point i.val):ℂ)) ξ p‖ ≤ ε

include μ in
set_option maxHeartbeats 1500000 in
theorem uniform_shift (H : Hypothesis K) (hc : NormAlternative K)
    (hg : BroadGrowth K) (U : BallSupply K) (hR : 4^2 < Real.exp R.step)
    {A : ℝ} (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ Q : ℕ, (Real.log X)^32 ≤ (Q:ℝ) →
      ∀ {r M ρ : ℝ} (_ : 0 < r) (_ : r ≤ 1/2) (h₀ : r ≤ 1),
      0 < M → r^(dK+1)/A ≤ M → M = (∫ z, R.tent r z ∂μ) →
      (X^j)⁻¹ ≤ ρ → ρ ≤ 1/2 →
      R.ShiftBound μ U Q (R.density h₀ M) (X^j)⁻¹ ρ (C*ρ/r + primeError Q) := by
  obtain ⟨P,hP,hp⟩ := R.prime_far H hc hg U
  obtain ⟨T,hT,h⟩ := outer_mass U
  obtain ⟨Q₀,h₁⟩ := eventually_atTop.mp h
  let C := P + 32*8^dK*A*T
  refine ⟨C,by unfold C; positivity,fun j => ?_⟩
  filter_upwards [hp j,eventually_gt_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1+(Q₀:ℝ)))] with X hx hX hl
  intro Q hQ r M ρ hr hr' h₀ hm hm' hM hd hd' χ hχ hf ξ
  have hq := (le_self_pow₀ (by linarith : 1 ≤ Real.log X) (by decide : 32 ≠ 0)).trans hQ
  have hQ' : 0 < Q := by exact_mod_cast (by linarith : 0 < (Q:ℝ))
  have hδ : 0 < (X^j)⁻¹ := by positivity
  have hρ := hδ.trans_le hd
  let σ := angularPart ((ξ*χ).comp R.project)
  obtain ⟨t,hs⟩ := polar_decomposition ((ξ*χ).comp R.project)
  rw [R.shift_amp μ U Q _ _ _ hs,norm_mul]
  by_cases hξ : R.Calm ρ ξ
  · obtain ⟨h₂,h₃⟩ := R.shifted_band hd hχ hf hξ
    have hh := hx Q hQ' hQ hδ le_rfl (hd.trans hd') hρ hd' _ h₂ h₃ σ t hs
    refine (mul_le_of_le_one_left (norm_nonneg _)
      (coeff_unit μ (R.density_probability μ h₀ hm hM).mass ξ)).trans
        (hh.trans (add_le_add ?_ le_rfl))
    rw [le_div_iff₀ hr]
    exact (mul_le_of_le_one_right (by positivity) h₀).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hρ.le)
  have hq₀ : Q₀ ≤ Q := by exact_mod_cast (by linarith : (Q₀:ℝ) ≤ Q)
  have hb := (edge_trivial (U:=U) (Q:=Q) (by decide : 0 < 1)
    (1 : MulChar (labelRing K 1) ℂ) σ t).trans (h₁ Q hq₀)
  have h₄ := R.local_decay μ hR hr hr' h₀ hm ha hm' hρ hd' ξ hξ
  apply le_trans (mul_le_mul h₄ hb (norm_nonneg _) (by positivity))
  apply le_trans _ (le_add_of_nonneg_right (by unfold primeError; positivity))
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hr.le
  unfold C
  linarith only [mul_nonneg hP hρ.le]

end SarnakK.PrimeTransfer.ArchPeriod
