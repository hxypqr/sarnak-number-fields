module

public import SarnakK.EdgeParameters
public import SarnakK.CharBridgeConvexity

/-!
# Uniform operator and finite quotient estimates on the extracted graph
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

open MarkGraph
variable {U P : BallSupply K} {Z : Finset (𝓞 K)}
  {F : ↥Z → 𝓞 K → ℂ} {u H N : ℕ} {E : SimLift.Arcs Z (P.T (2^u))}
  {L X B C θ r A c κ : ℝ}

open Filter

def UniformJoint (P : BallSupply K) (L c C : ℝ) : Prop :=
  ∀ B : ℝ, 0 < B → ∃ α β k : ℝ, 0 < α ∧ 0 < β ∧ 0 < k ∧
  ∀ j : ℕ, ∀ᶠ X : ℝ in atTop, ∀ {u H N : ℕ},
  (Real.log X)^32 ≤ ((2^u:ℕ):ℝ) → ((2^u:ℕ):ℝ) ≤ X →
  0 < H → 8*k*H ≤ X → c*B < N →
  ∀ {Z : Finset (𝓞 K)} {F : ↥Z → 𝓞 K → ℂ}
    {E : SimLift.Arcs Z (P.T (2^u))} {C' θ : ℝ},
    Rich Z (P.T (2^u)) E F H (2^u) N L X B C' θ →
    Joint E (α*(X/H)^dK) C (β*(X/H)^dK) (2*primeError (2^u)) (X^j)

set_option maxHeartbeats 2600000 in
include μ in
theorem rich_joint_period (hK : Hypothesis K) (hc : NormAlternative K)
    (hg : BroadGrowth K) (hL : 1 < L)
    (hR : (L*4)^2 < Real.exp R.step)
    (hin : Metric.ball (1:V) P.r ⊆ Metric.ball (1:V) (U.r/2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ UniformJoint P L c C := by
  have hl := zero_lt_one.trans hL
  have hR' : 4^2 < Real.exp R.step :=
    lt_trans (by nlinarith [sq_nonneg (L-1)]) hR
  obtain ⟨A,c,hA,hc',_,hs⟩ := R.edge_smears μ hR'
  obtain ⟨M,hM,ht⟩ := R.uniform_graph_tests μ hK hc hg U hA
  obtain ⟨κ,hκ,ha⟩ := inner_atoms U P hin
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.mp ha
  let C := (∑' ξ, 2*M ξ^2) + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (tsum_nonneg fun _ => by positivity) one_pos
  refine ⟨6*L*(16*L/c),C,by positivity,hC,fun B hB => ?_⟩
  let k := 16*L/c*B
  have hk : 0 < k := by unfold k; positivity
  refine ⟨edgeScale dK k κ,A*k⁻¹^dK,k,by unfold edgeScale; positivity,
    by positivity,hk,fun j => ?_⟩
  filter_upwards [ht j,eventually_gt_atTop (0:ℝ),eventually_ge_atTop k⁻¹,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1+(Q₀:ℝ)))] with X hx hX h₀ hlog
  intro u H N hq hQ hH h₁ hN Z F E C' θ h
  have ht' := (le_self_pow₀ (by linarith : 1 ≤ Real.log X) (by decide : (32:ℕ) ≠ 0)).trans hq
  have hn : Q₀ ≤ 2^u := by exact_mod_cast (by linarith : (Q₀:ℝ) ≤ ((2^u:ℕ):ℝ))
  obtain ⟨hsub,_,ha'⟩ := hQ₀ _ hn
  obtain ⟨hr,hr',hgap,hδ⟩ := scale_bounds hc' hl hB hX hH hN h₀ h₁
  let r := k*H/X
  have hr₀ : 0 < r := by unfold r; positivity
  obtain ⟨s,hs'⟩ := hs _ hr₀ hr'
  have hp := R.rich_test μ hl hX hB hR h hr₀ hr' hgap hδ s hs' hκ hsub ha'
  obtain ⟨he,he'⟩ := radius_scale (κ:=κ) dK hk hX hH
  rw [← he,mul_assoc A,← he']
  exact (hx _ hq hQ s hr).joint hp (le_add_of_nonneg_right zero_le_one) le_rfl

theorem rich_joint (hK : Hypothesis K) (hc : NormAlternative K)
    (hg : ConductorEstimate K) (hL : 1 < L)
    (hin : Metric.ball (1:V) P.r ⊆ Metric.ball (1:V) (U.r/2)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ UniformJoint P L c C := by
  let T := (L*4)^2+2
  have ht : 1 < T := by unfold T; nlinarith [sq_nonneg (L*4)]
  let Q : ArchPeriod K := ⟨Real.log T,Real.log_pos ht⟩
  have hQ : (L*4)^2 < Real.exp Q.step := by
    change _ < Real.exp (Real.log T)
    rw [Real.exp_log (zero_lt_one.trans ht)]
    unfold T
    linarith
  let : MeasurableSpace Q.Torus := borel _
  let : BorelSpace Q.Torus := ⟨rfl⟩
  let ν : Measure Q.Torus := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure ν :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Q.Torus))⟩
  let : ν.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  exact Q.rich_joint_period ν hK hc hg.broad hL hQ hin

end SarnakK.PrimeTransfer.ArchPeriod
