module

public import SarnakK.RowBridgeBill
public import SarnakK.RowBridgeError

/-!
# The common top observation from the aligned prime fits
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter Topology NumberField MeasureTheory RecordFit
open scoped Classical BigOperators BoundedContinuousFunction

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K

variable {V J : Type} [Fintype V]
    {q m : Ideal (𝓞 K)} {T : Finset (𝓞 K)}
    [∀ i, Fintype (𝓞 K ⧸ principalRow T i)]
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    [Fintype (𝓞 K ⧸ q)]

def predictionWord (μ : Measure Y) (y : Y) : Set.Icc (-1 : ℝ) 1 :=
  ⟨clipped μ 0 y,abs_le.mp (clipped_bound μ 0 y)⟩

omit [Fintype V] [Fintype (𝓞 K ⧸ q)] [∀ i, Fintype (𝓞 K ⧸ principalRow T i)] in
theorem publicWords_bound [Nonempty ↥T] (e : Coordinates K) (hq : q ≠ ⊥)
    {A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ} (hA : ∀ b j x i, |A b j x i| ≤ 1)
    (pick : Y → J) (y : Y) (x : V) : |publicWords e hq A pick y x| ≤ 1 :=
  (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun i _ => hA _ _ _ i)

omit [Fintype (𝓞 K ⧸ q)] in
theorem sampledWeight_measurable (e : Coordinates K) (hq : q ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) : Measurable (sampledWeight e hq W) := by
  let _ := timed_borel K
  exact ((continuous_readIdeal e q hq W).comp
    (continuous_snd : Continuous (fun y : Y => y.2))).measurable

omit [Fintype V] [Fintype (𝓞 K ⧸ q)] [∀ i, Fintype (𝓞 K ⧸ principalRow T i)] in
theorem publicWords_measurable [Fintype J] (e : Coordinates K) (hq : q ≠ ⊥)
    (A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ) {pick : Y → J}
    (hp : ∀ j, MeasurableSet {y | pick y = j}) (x : V) :
    Measurable (fun y => publicWords e hq A pick y x) := by
  let f (j : J) := sampledWeight e hq (fun b => common (A b j x))
  have he : (fun y => publicWords e hq A pick y x) =
      (fun y => ∑ j, if pick y = j then f j y else 0) := by
    funext y
    rw [Fintype.sum_ite_eq]
    rfl
  rw [he]
  apply Finset.measurable_sum
  intro j _
  exact Measurable.ite (hp j)
    (show Measurable (f j) from sampledWeight_measurable e hq _) measurable_const

set_option maxHeartbeats 1600000 in
theorem TimedSamples.transfer_top (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (hq : q ≠ ⊥) (hn : ∀ i, principalRow T i ≠ ⊥)
    (hc : ∀ i, IsCoprime q (principalRow T i))
    (hp : Pairwise (fun i j => IsCoprime (principalRow T i) (principalRow T j)))
    (hm : m ≠ ⊥) (hle : q ≤ m) (a : 𝓞 K ⧸ m)
    (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m)) (hv : ∀ i, Ideal.Quotient.mk m (v i) = E i)
    (W : (𝓞 K ⧸ q) → ℝ) (A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ)
    {δ : ℝ} (he : ∀ b, Ideal.Quotient.factor hle b = a →
      HasEnvelope (principalRow T) v (publicWeights q v W b) (A b) readWord δ)
    (pick : Y → J) (F : Y → V → ↥T → ℝ)
    (hi : Integrable (alignedRead e hm a (timedBill e hq (principalRow T) hn v
      (publicWeights q v W) F (shiftedTarget e v (predictionWord μ)))) μ)
    (hit : ∀ᵐ y ∂μ, readIdeal e m hm y.2 = a → ∀ x i,
      timedMarks e (principalRow T) hn v y x i ≠ 0 →
      A (readIdeal e q hq y.2) (pick y) x i = F y x i)
    (hcost : Integrable (markedError e T (sampledWeight e hq W)
      (alignWord e hm a v E (publicWords e hq A pick)) (prediction μ 0)) μ) :
    (∫ y, markedError e T (sampledWeight e hq W)
      (alignWord e hm a v E (publicWords e hq A pick)) (prediction μ 0) y ∂μ) ≤
      μ.real Set.univ * δ + ∫ y, alignedRead e hm a (timedBill e hq (principalRow T) hn v
        (publicWeights q v W) F (shiftedTarget e v (predictionWord μ))) y ∂μ := by
  let C := alignWord e hm a v E (publicWords e hq A pick)
  let g := markedError e T (sampledWeight e hq W) C (fun y => (predictionWord μ y : ℝ))
  have hag : g =ᵐ[μ] markedError e T (sampledWeight e hq W) C (prediction μ 0) := by
    filter_upwards [clipped_ae μ 0] with y hy
    simp only [g,markedError,predictionWord,hy,map_zero]
  obtain ⟨hgi,hg⟩ := alignedRead_integral hs hm a v E hv (hcost.congr hag.symm)
  have hid := bill_identity e hq hn hm a v E hv W A pick F (predictionWord μ)
  have hgap := h.public_envelope hs hq hn hc hp hm hle a v (publicWeights q v W) A he
    pick F (shiftedTarget e v (predictionWord μ)) (by rw [hid]; exact hgi.sub hi) hit
  rw [hid,integral_sub hgi hi,hg,integral_congr_ae hag] at hgap
  exact sub_le_iff_le_add.mp hgap

end SarnakK.OrdinaryLaw
