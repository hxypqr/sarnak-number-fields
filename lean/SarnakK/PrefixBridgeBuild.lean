module

public import SarnakK.PrefixBridgePublic
public import SarnakK.PrefixBridgeLoss
public import SarnakK.PrefixBridgeExpense

/-!
# One recovery stage from top-row fits

The same upper law, dyadic side and public residue are used for
fitting, decoding, and bounding the error on the source. A record
and both row costs can vary over the prefix tuples. Only the
weighted mean of the two costs enters the final estimate.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory Hecke PrimeTransfer Metric CellLaw Frequency
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A₀ : BallSupply K} {L : UpperBox e Ω R U A₀}

def prefixLossFactor (L : UpperBox e Ω R U A₀) (D : ℝ) : ℝ :=
  ((2*L.B)^dK * D) * (4/3 * (3:ℝ)^dK + 4)

structure PrefixStage.Control {N : ℕ} (Z : PrefixStage L N) (C D H W ξ : ℝ) : Prop where
  variance : 0 ≤ Z.variance ∧ Z.variance ≤ ξ
  expense : Z.cost ≤ prefixTotal C D * (H^2 * prefixRoom H ((N : ℝ)^dK) W)
  loss : Z.loss ≤ prefixLossFactor L D * ξ

set_option maxHeartbeats 1600000 in
theorem prefix_scheme_of_budget {C D : ℝ} (hc : 1 ≤ C) (hd : 1 ≤ D)
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (h : ∀ m : ℕ, ∀ ξ : ℝ, 0 < ξ →
      ∃ (N : ℕ) (H W : ℝ) (Z : PrefixStage L N), m ≤ N ∧ 1 ≤ H ∧ 1 ≤ W ∧
        Real.log (N : ℝ) / H ≤ ξ ∧
        (H^5 * W) * Real.log (N : ℝ) / (N : ℝ)^dK ≤ ξ ∧
        Z.Control C D H W ξ) : Nonempty (PrefixScheme L) := by
  let a := fun n : ℕ => 1 / ((n : ℝ)+1)
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : 0 < a n := by unfold a; positivity
  choose N H W Z hn hh hw ht hs hz using fun n => h n (a n) (hp n)
  have hn' (n) : 1 ≤ (N n : ℝ) := by exact_mod_cast (show 1 ≤ N n from (Z n).pos)
  refine ⟨PrefixScheme.ofStages Z (tendsto_atTop_mono hn tendsto_id) hR ?_ ?_ ?_⟩
  · refine prefix_budget_limit (prefixTotal_nonneg hc hd) hn' hh hw ?_
      (Eventually.of_forall fun n => (hz n).expense) ?_ ?_
    · intro n
      let _ := (Z n).finite
      let _ := (Z n).inh
      exact (Z n).B.cost_nonneg
    · exact squeeze_zero (fun n => div_nonneg (Real.log_nonneg (hn' n))
        (zero_le_one.trans (hh n))) ht ha
    · refine squeeze_zero ?_ hs ha
      intro n
      exact div_nonneg (mul_nonneg (mul_nonneg
        (pow_nonneg (zero_le_one.trans (hh n)) _) (zero_le_one.trans (hw n)))
        (Real.log_nonneg (hn' n))) (by positivity)
  · exact squeeze_zero (fun n => (hz n).variance.1) (fun n => (hz n).variance.2) ha
  · have hlim := ha.const_mul (prefixLossFactor L D)
    rw [mul_zero] at hlim
    exact squeeze_zero (fun n => (Z n).error_nonneg.trans ((Z n).error_le hR))
      (fun n => (hz n).loss) hlim

variable {S A : Type} [Fintype S] [DecidableEq S] [Fintype A]
    {J : S → Type} [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    {I : ∀ s, J s → Type} [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    {P : Labels J I → Ideal (𝓞 K)} {m : A → Ideal (𝓞 K)} (F : PrefixFrame P m)

variable [∀ t, Fintype (𝓞 K ⧸ P t)] [∀ t, Nontrivial (𝓞 K ⧸ P t)]
    [∀ s j, Nontrivial (I s j)]

set_option maxHeartbeats 3000000 in
theorem PrefixFrame.build_stage {N : ℕ} [Nonempty ↥(A₀.T N)]
    (hR : Tendsto R (U : Filter ℕ) atTop)
    (hN : 0 < N) (hsize : (2 : ℝ)^dK < 3/4 * (N : ℝ)^dK)
    (htop : ∀ p ∈ A₀.T N, ∀ x : Fin dK → ℝ, ‖timeMul e p x‖ ≤ 3 * (N : ℝ) * ‖x‖)
    (hstart : ∀ p ∈ A₀.T N, IsCoprime F.c (Ideal.span {p}))
    (hcells : ∀ p ∈ A₀.T N, IsCoprime (⨅ t, P t) (Ideal.span {p}))
    {C D H W ξ : ℝ} (h : PrefixIdealBound K C) (hc : 1 ≤ C) (hd : 1 ≤ D)
    (hh : 1 ≤ H) (hw : 1 ≤ W) (hξ : 0 ≤ ξ) (hm : Function.Injective m)
    (hnorm : ∀ u, (Ideal.absNorm (Ideal.span {F.d u}) : ℝ) ≤ D*H)
    (k n : (∀ s, J s) → ℕ) (hk : ∀ j, 0 < k j)
    (hbound : ∀ u, 3 * ‖timeMul e (F.d u)‖ ≤ k (prefixTuple u))
    (hscale : ∀ j, (k j : ℝ)^dK ≤ D * F.scale j)
    {M : ℝ} (hM : 0 ≤ M) (htiles : ((tiles e (M+1)).card : ℝ) ≤ D)
    (hlength : ∀ j, (k j : ℝ) * N ≤ M * ((2^(n j) : ℕ) : ℝ))
    (hside : ∀ j, ((2^(n j) : ℕ) : ℝ)^dK ≤ D*((N : ℝ)^dK*H))
    (E : (∀ s, J s) → Type) [∀ j, Fintype (E j)] [∀ j, Nonempty (E j)]
    (hletters : ∀ j, Real.log (Ideal.absNorm F.c) + Real.log (Fintype.card (E j)) ≤
      D*prefixRoom H ((N : ℝ)^dK) W)
    (δ ε : (∀ s, J s) → ℝ) (hpos : ∀ j, 0 ≤ δ j + ε j)
    (hrow : (∑ j : (∀ s, J s), (∏ s, F.p s (j s)) * (δ j + ε j)) ≤ ξ)
    (hvar : F.variance ≤ ξ) (hmiss : F.missing ≤ ξ)
    (G : ∀ j, F.topData L N (k j) (n j) j (E j) (δ j) (ε j)) :
    ∃ Z : PrefixStage L N, Z.Control C D H W ξ := by
  choose B hB hcost herr using fun j =>
    PrefixFrame.choose_data_word L F hR hstart hcells hsize j (G j)
  let X : PrefixBoxes L N F B := {
    positive := hN
    available := inferInstance
    top := htop
    start := hstart
    cells := hcells
    k := k
    pos := hk
    bound := hbound
    M := M
    nonneg := hM
    length j := by rw [hB]; exact hlength j
  }
  refine ⟨X.stage,⟨?_,?_,?_⟩⟩
  · rw [X.variance]
    exact ⟨F.variance_nonneg,hvar⟩
  · refine X.expense h hc hd hh hw hm hnorm htiles ?_ ?_
    · intro j
      rw [hB]
      exact hside j
    · intro j
      have hz : 1 ≤ (N : ℝ)^dK :=
        one_le_pow₀ (by exact_mod_cast (show 1 ≤ N from hN))
      have hp := prefixPublic_cost F.hc F.period_ne hz hh (zero_lt_one.trans_le hd) (hside j)
      rw [hcost j]
      linarith only [hp,hletters j]
  · have he (j) : X.stage.marked j ≤
        (L.law (3*N*X.k j) : Measure Y).real Set.univ * (δ j + ε j) := by
      rw [X.marked_eq]
      exact herr j
    refine (X.loss_mean hR hscale hξ hmiss (fun j => δ j + ε j) hpos he).trans ?_
    have hb : 0 ≤ (2*L.B)^dK * D :=
      mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) L.pos.le) _) (zero_le_one.trans hd)
    unfold prefixLossFactor
    rw [mul_assoc ((2*L.B)^dK * D),add_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hrow (by positivity)) le_rfl) hb

end SarnakK.OrdinaryLaw
