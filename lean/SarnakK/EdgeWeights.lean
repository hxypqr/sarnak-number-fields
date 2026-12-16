module

public import SarnakK.EdgeAtoms

/-!
# Uniform nonvanishing of embedded atoms and bounded total variation
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField Filter Topology MeasureTheory Hecke Metric
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K
open ColourMatrix Frequency
open scoped ContDiff

theorem outer_mass (U : BallSupply K) :
    ∃ V₀ : ℝ, 0 < V₀ ∧ ∀ᶠ Q in atTop,
    (∑ p : ↥(U.T Q), |edgeAtom U Q p.val|) ≤ V₀ := by
  obtain ⟨a,ha,h⟩ := U.count
  refine ⟨a+a,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,(tendsto_order.mp h).2 (a+a) (by linarith)] with Q hQ ht
  refine le_trans ?_ ht.le
  conv_rhs => rw [Finset.sum_div,← Finset.sum_attach]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [abs_of_nonneg (edge_caps U hQ p.property).1.1]
  exact (edge_caps U hQ p.property).2

theorem inner_atoms (U P : BallSupply K)
    (hin : ball (1:V) P.r ⊆ ball (1:V) (U.r/2)) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ᶠ Q in atTop,
    P.T Q ⊆ U.T Q ∧ 0 < ((P.T Q).card:ℝ) ∧
      ∀ p ∈ P.T Q, κ / (P.T Q).card ≤ edgeAtom U Q p := by
  obtain ⟨c,hc,h⟩ := P.count
  refine ⟨c/8,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop 4,(tendsto_order.mp h).1 (c/2)
    (by linarith)] with Q hQ ht
  change c/2 < (∑ p ∈ P.T Q, Real.log (Ideal.absNorm (Ideal.span {p}):ℝ))/(Q:ℝ)^dK at ht
  have hn : 0 < ((P.T Q).card:ℝ) := by
    by_contra! hbad
    have he : P.T Q = ∅ := Finset.card_eq_zero.mp
      (Nat.eq_zero_of_le_zero (by exact_mod_cast hbad))
    rw [he,Finset.sum_empty,zero_div] at ht
    linarith
  refine ⟨fun p hp => (edgeAtom_inner U hin hp).1,hn,fun p hp => ?_⟩
  rw [div_le_iff₀ hn]
  have hm : c/2 ≤ (P.T Q).card * (4 * edgeAtom U Q p) := by
    refine ht.le.trans ?_
    rw [Finset.sum_div,← nsmul_eq_mul,← Finset.sum_const]
    refine Finset.sum_le_sum fun q hq => ?_
    rw [(edgeAtom_inner U hin hp).2,← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith [(edge_log P hQ hq).2,(edge_log P hQ hp).1]) (by positivity)
  linarith

end SarnakK.PrimeTransfer
