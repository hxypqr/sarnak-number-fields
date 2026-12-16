module

public import SarnakK.RowBridgePrimeFit
public import SarnakK.RowBridgeDrop

/-!
# Choosing the alignment and recovering the whole source window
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


omit [IsFiniteMeasure μ] in
theorem exists_good_align (e : Coordinates K) (hm : m ≠ ⊥) {g : Y → ℝ}
    (hg : Integrable g μ) :
    ∃ a : 𝓞 K ⧸ m, (∫ y, alignedRead e hm a g y ∂μ) ≤ ∫ y, g y ∂μ := by
  let _ := @Fintype.ofFinite (𝓞 K ⧸ m)
    ((Ideal.absNorm_ne_zero_iff m).mp (Ideal.absNorm_eq_zero_iff.not.mpr hm))
  have hi (a : 𝓞 K ⧸ m) := alignedRead_integrable e hm a hg
  have he (y : Y) : (𝔼 a : 𝓞 K ⧸ m, alignedRead e hm a g y) = g y := by
    simp only [alignedRead,← Finset.mul_expect,← ideal_quotient_card,Fintype.card_mul_expect,
      Fintype.sum_ite_eq]
  have hu : (𝔼 a : 𝓞 K ⧸ m, ∫ y, alignedRead e hm a g y ∂μ) = ∫ y, g y ∂μ := by
    rw [← integral_rows (fun a => alignedRead e hm a g) hi]
    exact integral_congr_ae (Eventually.of_forall he)
  obtain ⟨a,_,ha⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hu.le
  exact ⟨a,ha⟩

variable {Ψ : Set (Fin (Module.finrank ℚ K) → ℝ)} {U : Ultrafilter ℕ}
    {ν : Measure (TimedOrbit K)} [IsFiniteMeasure ν]

set_option maxHeartbeats 1800000 in
theorem TimedSamples.fit_top [Fintype J] [Nonempty ↥T]
    (hν : TimedSamples e Ψ R l ν)
    (hshift : ∀ i, MeasurePreserving (timedShift e i) ν ν)
    (hq : q ≠ ⊥) (hn : ∀ i, principalRow T i ≠ ⊥)
    (hcop : ∀ i, IsCoprime q (principalRow T i))
    (hpair : Pairwise (fun i j => IsCoprime (principalRow T i) (principalRow T j)))
    (hm : m ≠ ⊥) (hle : q ≤ m) (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m))
    (hv : ∀ i, Ideal.Quotient.mk m (v i) = E i)
    (W : (𝓞 K ⧸ q) → ℝ) (A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ)
    {δ : ℝ} (he : ∀ b, HasEnvelope (principalRow T) v (publicWeights q v W b) (A b) readWord δ)
    (pick : Y → J) (F : Y → V → ↥T → ℝ)
    (hi : Integrable (timedBill e hq (principalRow T) hn v
      (publicWeights q v W) F (shiftedTarget e v (predictionWord ν))) ν)
    (hit : ∀ᵐ y ∂ν, ∀ x i, timedMarks e (principalRow T) hn v y x i ≠ 0 →
      A (readIdeal e q hq y.2) (pick y) x i = F y x i)
    (hmeas : ∀ j, MeasurableSet {y | pick y = j}) (hA : ∀ b j x i, |A b j x i| ≤ 1)
    (hw₀ : ∀ b, 0 ≤ W b) {B : ℝ} (hB : ∀ b, W b ≤ B) :
    ∃ a : 𝓞 K ⧸ m,
      (∫ y, markedError e T (sampledWeight e hq W)
        (alignWord e hm a v E (publicWords e hq A pick)) (prediction ν 0) y ∂ν) ≤
      ν.real Set.univ * δ + ∫ y, timedBill e hq (principalRow T) hn v (publicWeights q v W)
        F (shiftedTarget e v (predictionWord ν)) y ∂ν := by
  obtain ⟨a,ha⟩ := exists_good_align e hm hi
  have hw := sampledWeight_measurable e hq W
  have hw' (y : Y) : 0 ≤ sampledWeight e hq W y := hw₀ _
  have hB' (y : Y) : sampledWeight e hq W y ≤ B := hB _
  have hc := alignWord_measurable e hm a v E (publicWords_measurable e hq A hmeas)
  have hu := alignWord_bound e hm a v E (publicWords_bound e hq hA pick)
  refine ⟨a,le_trans ?_ (add_le_add le_rfl ha)⟩
  refine hν.transfer_top hshift hq hn hcop hpair hm hle a v E hv W A (fun b _ => he b)
    pick F (alignedRead_integrable e hm a hi) ?_
    (markedError_integral (ν := ν) e T hw hw' hB' hc hu).1
  exact hit.mono fun _ hy _ => hy

set_option maxHeartbeats 2200000 in
theorem TimedSamples.fit_top_window [Fintype J] [Nonempty ↥T]
    (h : TimedSamples e Ω R (U : Filter ℕ) μ)
    (hb : volume (frontier Ω) = 0) (hR : Tendsto R (U : Filter ℕ) atTop)
    (hν : TimedSamples e Ψ R (U : Filter ℕ) ν) (hΨ : Bornology.IsBounded Ψ)
    (hshift : ∀ i, MeasurePreserving (timedShift e i) ν ν)
    (hq : q ≠ ⊥) (hn : ∀ i, principalRow T i ≠ ⊥)
    (hcop : ∀ i, IsCoprime q (principalRow T i))
    (hpair : Pairwise (fun i j => IsCoprime (principalRow T i) (principalRow T j)))
    (hm : m ≠ ⊥) (hle : q ≤ m) (v : V → 𝓞 K) (E : V ≃ (𝓞 K ⧸ m))
    (hv : ∀ i, Ideal.Quotient.mk m (v i) = E i)
    (W : (𝓞 K ⧸ q) → ℝ) (A : (𝓞 K ⧸ q) → J → V → ↥T → ℝ)
    {δ : ℝ} (he : ∀ b, HasEnvelope (principalRow T) v (publicWeights q v W b) (A b) readWord δ)
    (pick : Y → J) (F : Y → V → ↥T → ℝ)
    (hi : Integrable (timedBill e hq (principalRow T) hn v
      (publicWeights q v W) F (shiftedTarget e v (predictionWord ν))) ν)
    (hit : ∀ᵐ y ∂ν, ∀ x i, timedMarks e (principalRow T) hn v y x i ≠ 0 →
      A (readIdeal e q hq y.2) (pick y) x i = F y x i)
    (hmeas : ∀ j, MeasurableSet {y | pick y = j}) (hA : ∀ b j x i, |A b j x i| ≤ 1)
    (hw₀ : ∀ b, 0 ≤ W b) {B : ℝ} (hB : ∀ b, W b ≤ B)
    (hp : ∀ p ∈ T, Prime (Ideal.span {p})) (hs : ∀ p ∈ T, Ω ⊆ (timeMul e p) ⁻¹' Ψ)
    (hinv : ∀ p ∈ T, ∀ᵐ y ∂μ, sampledWeight e hq W (timedDilate e p y) = sampledWeight e hq W y)
    {d : ℝ} (hd : 0 ≤ d) (hl : ∀ i : ↥T, d ≤ (Ideal.absNorm (principalRow T i) : ℝ)) :
    ∃ a : 𝓞 K ⧸ m,
      d * (𝔼 i : ↥T, ∫ y, sampledWeight e hq W y *
        (alignWord e hm a v E (publicWords e hq A pick) (timedDilate e i.val y) +
          prediction μ 0 y)^2 ∂μ) ≤
      ν.real Set.univ * δ + ∫ y, timedBill e hq (principalRow T) hn v (publicWeights q v W)
        F (shiftedTarget e v (predictionWord ν)) y ∂ν := by
  obtain ⟨a,ha⟩ := hν.fit_top hshift hq hn hcop hpair hm hle v E hv W A he pick F
    hi hit hmeas hA hw₀ hB
  have hw := sampledWeight_measurable e hq W
  have hw' (y : Y) : 0 ≤ sampledWeight e hq W y := hw₀ _
  have hB' (y : Y) : sampledWeight e hq W y ≤ B := hB _
  have hc := alignWord_measurable e hm a v E (publicWords_measurable e hq A hmeas)
  have hu := alignWord_bound e hm a v E (publicWords_bound e hq hA pick)
  have hr := h.drop_top hb hR hν hΨ T hp hs hw hw' hB' hc hu hinv hd hl
  exact ⟨a,hr.trans ha⟩

end SarnakK.OrdinaryLaw
