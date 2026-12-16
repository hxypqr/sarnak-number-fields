module

public import SarnakK.EdgeExceptions
public import SarnakK.EdgeExpansion

/-!
# All character bounds for an enlarged prime ball on a logarithmic window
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

variable {U : BallSupply K} {Q : ℕ} {D ε L : ℝ}
  {s : R.Smear μ r A} {M : (R.Torus →ₜ* Circle) → ℝ}

open Filter

include μ in
set_option maxHeartbeats 1600000 in
theorem uniform_graph_tests (H : Hypothesis K) (hc : NormAlternative K)
    (hg : BroadGrowth K) (U : BallSupply K) (hA : 0 < A) :
    ∃ M : (R.Torus →ₜ* Circle) → ℝ, Summable (fun ξ => 2*M ξ^2) ∧
    ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ Q : ℕ, (Real.log X)^32 ≤ (Q:ℝ) → (Q:ℝ) ≤ X →
    ∀ {r : ℝ} (s : R.Smear μ r A), (X^2)⁻¹ ≤ r →
      R.TestBounds μ U Q s M (X^j) (edgeCap dK Q) (primeError Q) (2*primeError Q) := by
  obtain ⟨M,hs,h⟩ := R.uniform_test μ H hc hg U
  obtain ⟨T,hT,ht⟩ := outer_mass U
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp ht
  refine ⟨M,hs,fun j => ?_⟩
  let k := 2*(dK+1)+2
  have hd := (Module.finrank_pos : 0 < dK)
  filter_upwards [h j k,edge_exception hd j,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (4+(Q₀:ℝ))),
    eventually_ge_atTop (8*A*T),eventually_ge_atTop (2:ℝ)] with X hx he hlog hX hX'
  intro Q hq hQ r S hr
  have hx' : 1 ≤ X := by linarith
  have hq' := (le_self_pow₀ (by linarith : 1 ≤ Real.log X) (by decide : (32:ℕ) ≠ 0)).trans hq
  have h₄ : 4 ≤ Q := by exact_mod_cast (by linarith : (4:ℝ) ≤ Q)
  have h₁ : (1:ℝ) ≤ Q := by linarith
  have hp : 0 < X := by linarith
  have hδ : (X^k)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num)
      (hX'.trans (le_self_pow₀ hx' (by unfold k; omega)))
  apply hx Q (by omega) hq (by positivity : 0 < (X^k)⁻¹) le_rfl hδ S
  · exact div_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (one_le_pow₀ h₁))) (by positivity)
  · exact fun p hp' => (edge_caps U h₄ hp').1
  · exact he Q hq hQ
  · have hQ' : Q₀ ≤ Q := by exact_mod_cast (by linarith : (Q₀:ℝ) ≤ Q)
    exact edge_tail hA.le (Finset.sum_nonneg fun _ _ => abs_nonneg _) (hQ₀ Q hQ')
      hx' hX hr h₁ hQ

end SarnakK.PrimeTransfer.ArchPeriod
