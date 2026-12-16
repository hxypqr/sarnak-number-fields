module

public import SarnakK.EdgeTestData
public import SarnakK.CharBridgeEdgeTail

/-!
# Joint control of every congruence and every frequency up to a polynomial conductor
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

def primeError (Q : ℕ) : ℝ := (Q:ℝ)^(-(1:ℝ)/20)

include μ in
set_option maxHeartbeats 1600000 in
theorem uniform_test (H : Hypothesis K) (hc : NormAlternative K)
    (hg : BroadGrowth K) (U : BallSupply K) :
    ∃ M : (R.Torus →ₜ* Circle) → ℝ, Summable (fun ξ => 2*M ξ^2) ∧
    ∀ j k : ℕ, ∀ᶠ X : ℝ in atTop,
    ∀ Q : ℕ, 0 < Q → (Real.log X)^32 ≤ (Q:ℝ) →
    ∀ {δ : ℝ}, 0 < δ → (X^k)⁻¹ ≤ δ → δ ≤ 1/2 →
    ∀ {r A L : ℝ} (s : R.Smear μ r A), 0 ≤ L →
      (∀ p ∈ U.T Q, edgeAtom U Q p ∈ Set.Icc 0 L) →
      (∀ b : ℕ, 0 < b → (b:ℝ) ≤ X^j → (b.primeFactors.card:ℝ)*dK*L ≤ primeError Q) →
      8*δ*A*(r⁻¹)^(dK+1)*(∑ p : ↥(U.T Q), |edgeAtom U Q p.val|) ≤ primeError Q →
      R.TestBounds μ U Q s M (X^j) L (primeError Q) (2*primeError Q) := by
  obtain ⟨a,u,c,B,C,L,N,ha,hu,hc',hB,hC,hL,hN,M,hM,hs,h⟩ :=
    R.main_estimate μ H hc hg U
  refine ⟨M,hs,fun j k => ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),edgeError_tail ha hu hc' hB hC hL hN
    (Module.finrank_pos : 0 < dK) j k] with X hX hx
  intro Q hQ hq δ hδ hδ' hd r A L' S hL' hw hcost ht
  have hp : 0 ≤ primeError Q := by unfold primeError; positivity
  refine ⟨one_le_pow₀ hX,by linarith,hs,hL',hw,fun b hb hD => ?_,?_⟩
  · linarith only [hcost b hb hD]
  intro b hb hD η ξ
  refine R.screened μ S hb η ξ hδ hd (hM ξ) ht ?_
  intro hξ σ t he
  exact (h hb hQ hδ (by linarith) η ξ hξ σ t he).trans
    (add_le_add le_rfl (hx b Q hb hD hq δ hδ' (by linarith)))

end SarnakK.PrimeTransfer.ArchPeriod
