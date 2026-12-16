module

public import SarnakK.RowBridgeAligned

/-!
# One common observation on the conditioned timed law

The record, the target and the fitted rows can inspect the entire
sample. Only the table of hypothetical reconstructions must be fixed
before the top residues are drawn. No independence between the record
and the top residues is assumed.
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
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
    {I : Type} [Fintype I] [DecidableEq I]
    {q : Ideal (𝓞 K)} [Fintype (𝓞 K ⧸ q)]
    {p : I → Ideal (𝓞 K)} [∀ i, Fintype (𝓞 K ⧸ p i)]

variable {V J : Type} [Fintype V]

def timedMarks (e : Coordinates K) (p : I → Ideal (𝓞 K))
    [∀ i, Fintype (𝓞 K ⧸ p i)] (hn : ∀ i, p i ≠ ⊥)
    (v : V → 𝓞 K) (y : Y) : V → I → ℝ :=
  markVector (residueHit (required p v)) (readRows e p hn y)

omit [Fintype I] [DecidableEq I] [Fintype V] in
theorem timedMarks_eq (e : Coordinates K) (hn : ∀ i, p i ≠ ⊥)
    (v : V → 𝓞 K) (y : Y) (x : V) (i : I) :
    timedMarks e p hn v y x i =
      if readIdeal e (p i) (hn i) (timedShift e (v x) y).2 = 0 then
        (Ideal.absNorm (p i) : ℝ) else 0 := by
  simp only [timedMarks,markVector,residueHit,required,readRows,timedShift,
    readIdeal_shiftState,map_neg,eq_neg_iff_add_eq_zero,ideal_quotient_card]

def timedGap (e : Coordinates K) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    (p : I → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)] (hn : ∀ i, p i ≠ ⊥)
    (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → V → ℝ) (A : (𝓞 K ⧸ q) → J → V → I → ℝ)
    (pick : Y → J) (F : Y → V → I → ℝ) (target : Y → V → Set.Icc (-1 : ℝ) 1)
    (y : Y) : ℝ :=
  let b := readIdeal e q hq y.2
  fitGap (W b) (timedMarks e p hn v y) (A b (pick y)) (F y) (readWord (target y))

set_option maxHeartbeats 1400000 in
theorem TimedSamples.public_envelope (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ)
    (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hc : ∀ i, IsCoprime q (p i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    {m : Ideal (𝓞 K)} (hm : m ≠ ⊥) (hle : q ≤ m) (a : 𝓞 K ⧸ m)
    (v : V → 𝓞 K) (W : (𝓞 K ⧸ q) → V → ℝ) (A : (𝓞 K ⧸ q) → J → V → I → ℝ)
    {E : ℝ} (he : ∀ b, Ideal.Quotient.factor hle b = a → HasEnvelope p v (W b) (A b) readWord E)
    (pick : Y → J) (F : Y → V → I → ℝ) (target : Y → V → Set.Icc (-1 : ℝ) 1)
    (hi : Integrable (alignedRead e hm a (timedGap e hq p hn v W A pick F target)) μ)
    (hit : ∀ᵐ y ∂μ, readIdeal e m hm y.2 = a → ∀ x i, timedMarks e p hn v y x i ≠ 0 →
      A (readIdeal e q hq y.2) (pick y) x i = F y x i) :
    (∫ y, alignedRead e hm a (timedGap e hq p hn v W A pick F target) y ∂μ) ≤
      μ.real Set.univ * E := by
  have hex (b : 𝓞 K ⧸ q) : ∃ g : (∀ i, 𝓞 K ⧸ p i) → ℝ,
      Ideal.Quotient.factor hle b = a → (𝔼 z, g z) ≤ E ∧
        ∀ z j t, excess (W b) (markVector (residueHit (required p v)) z)
          (A b j) (readWord t) ≤ g z := by
    by_cases hb : Ideal.Quotient.factor hle b = a
    · obtain ⟨g,hg⟩ := he b hb
      exact ⟨g,fun _ => hg⟩
    · exact ⟨fun _ => 0,fun h' => (hb h').elim⟩
  choose g hg using hex
  refine h.public_upper hs hq hn hc hp hm hle a g (fun b hb => (hg b hb).1)
    _ hi ?_
  filter_upwards [hit,h.readIdeal_factor hq hm hle] with y hy hz ha
  have hu := (hg _ (hz.trans ha)).2 (readRows e p hn y) (pick y) (target y)
  exact (excess_at_hits (W (readIdeal e q hq y.2)) (timedMarks e p hn v y)
    (A (readIdeal e q hq y.2) (pick y)) (F y) (readWord (target y)) (hy ha)).symm.trans_le hu

end SarnakK.OrdinaryLaw
