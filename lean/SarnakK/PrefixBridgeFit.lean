module

public import SarnakK.RowBridgeSelection
public import SarnakK.PrefixBridgeStorage

/-!
# Encoding and fitting the upper word for a prefix

The public residue carries both the initial and the preceding cell
weights. Attaching it to the selected record gives a single alphabet
for the aligned word. The comparison with the target is under the
actual sampled upper law.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory PrimeTransfer RecordFit
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {ν : Measure (TimedOrbit K)} [IsFiniteMeasure ν]
    {V J : Type} {q m c r : Ideal (𝓞 K)} {T : Finset (𝓞 K)}

def prefixFitWord (A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ)
    (j : (𝓞 K ⧸ q) × J) (x : V) : ℝ :=
  common (A j.1 j.2 x)

def prefixFitPick (e : Coordinates K) (hq : q ≠ ⊥) (pick : Y → J) (y : Y) :
    (𝓞 K ⧸ q) × J :=
  (readIdeal e q hq y.2, pick y)

omit [NumberField K] in
theorem prefixFitWord_bound [Nonempty ↥T]
    {A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ} (hA : ∀ b j x i, |A b j x i| ≤ 1)
    (j : (𝓞 K ⧸ q) × J) (x : V) : |prefixFitWord A j x| ≤ 1 :=
  (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ => hA _ _ _ i)

theorem prefixFitWord_cost (q : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)]
    (J : Type) [Fintype J] [Nonempty J] :
    Real.log (Fintype.card ((𝓞 K ⧸ q) × J)) =
      Real.log (Ideal.absNorm q) + Real.log (Fintype.card J) := by
  rw [Fintype.card_prod,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),
    ideal_quotient_card]

def prefixUpperWeight (hqc : q ≤ c) (hqr : q ≤ r)
    (W : (𝓞 K ⧸ c) → ℝ) (L : (𝓞 K ⧸ r) → ℝ) (z : 𝓞 K ⧸ q) : ℝ :=
  W (Ideal.Quotient.factor hqc z) * L (Ideal.Quotient.factor hqr z)

theorem TimedSamples.prefixUpperWeight_ae (h : TimedSamples e Ω R l ν)
    (hq : q ≠ ⊥) (hc : c ≠ ⊥) (hr : r ≠ ⊥) (hqc : q ≤ c) (hqr : q ≤ r)
    (W : (𝓞 K ⧸ c) → ℝ) (L : (𝓞 K ⧸ r) → ℝ) :
    ∀ᵐ y ∂ν, sampledWeight e hq (prefixUpperWeight hqc hqr W L) y =
      W (readIdeal e c hc y.2) * L (readIdeal e r hr y.2) := by
  filter_upwards [h.readIdeal_factor hq hc hqc,h.readIdeal_factor hq hr hqr] with y hy hz
  rw [sampledWeight,prefixUpperWeight,hy,hz]

set_option maxHeartbeats 2200000 in
theorem TimedSamples.prefix_fit_top [Fintype V] [Fintype J] [Nonempty ↥T]
    [Fintype (𝓞 K ⧸ q)] [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
    (hν : TimedSamples e Ω R l ν) (hshift : ∀ i, MeasurePreserving (timedShift e i) ν ν)
    (hq : q ≠ ⊥) (hn : ∀ i, principalRow T i ≠ ⊥)
    (hcop : ∀ i, IsCoprime q (principalRow T i))
    (hpair : Pairwise (fun i j => IsCoprime (principalRow T i) (principalRow T j)))
    (hm : m ≠ ⊥) (hle : q ≤ m) (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m))
    (hv : ∀ i, Ideal.Quotient.mk m (v i) = E i)
    (hc : c ≠ ⊥) (hr : r ≠ ⊥) (hqc : q ≤ c) (hqr : q ≤ r)
    (W : (𝓞 K ⧸ c) → ℝ) (L : (𝓞 K ⧸ r) → ℝ)
    (hw : ∀ z, 0 ≤ W z) (hl : ∀ z, 0 ≤ L z)
    (A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ)
    {δ ε : ℝ} (he : ∀ b, HasEnvelope (principalRow T) v
      (publicWeights q v (prefixUpperWeight hqc hqr W L) b) (A b) readWord δ)
    (pick : Y → J) (F : Y → V → ↥T → ℝ)
    (hi : Integrable (timedBill e hq (principalRow T) hn v
      (publicWeights q v (prefixUpperWeight hqc hqr W L)) F
      (shiftedTarget e v (predictionWord ν))) ν)
    (hbill : (∫ y, timedBill e hq (principalRow T) hn v
      (publicWeights q v (prefixUpperWeight hqc hqr W L)) F
      (shiftedTarget e v (predictionWord ν)) y ∂ν) ≤ ν.real Set.univ * ε)
    (hit : ∀ᵐ y ∂ν, ∀ x i, timedMarks e (principalRow T) hn v y x i ≠ 0 →
      A (readIdeal e q hq y.2) (pick y) x i = F y x i)
    (hmeas : ∀ j, MeasurableSet {y | pick y = j}) (hA : ∀ b j x i, |A b j x i| ≤ 1) :
    ∃ a : 𝓞 K ⧸ m,
      (∫ y, markedError e T
        (fun z => W (readIdeal e c hc z.2) * L (readIdeal e r hr z.2))
        (alignWord e hm a v E (fun z => prefixFitWord A (prefixFitPick e hq pick z)))
        (prediction ν 0) y ∂ν) ≤ ν.real Set.univ * (δ + ε) := by
  let w := prefixUpperWeight hqc hqr W L
  have hw₀ (b) : 0 ≤ w b := mul_nonneg (hw _) (hl _)
  have hB (b) : w b ≤ ∑ z, w z :=
    Finset.single_le_sum (fun z _ => hw₀ z) (Finset.mem_univ b)
  obtain ⟨a,ha⟩ := hν.fit_top hshift hq hn hcop hpair hm hle v E hv w A he pick F
    hi hit hmeas hA hw₀ hB
  refine ⟨a,?_⟩
  rw [mul_add]
  refine le_trans (le_of_eq ?_) (ha.trans (add_le_add le_rfl hbill))
  refine integral_congr_ae ?_
  filter_upwards [hν.prefixUpperWeight_ae hq hc hr hqc hqr W L] with y hy
  exact congrArg (fun k => k * traceWeight e T y *
    (alignWord e hm a v E (publicWords e hq A pick) y - prediction ν 0 y)^2) hy.symm

end SarnakK.OrdinaryLaw