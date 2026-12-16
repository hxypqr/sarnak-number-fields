module

public import SarnakK.RowBridgeBands
public import SarnakK.RowBridgeExtra
public import SarnakK.RowBridgeTranslate
public import SarnakK.RowBridgeMark
public import SarnakK.RowBridgeCompare
public import SarnakK.LawEntropySigned

/-!
# Identifying the four signed lower-row weights with the two fitting tests
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot] {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]
variable {V T : Type} [Fintype T]
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    (P : T → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ P i)]
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥) (hN : ∀ i, P i ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (v : V → 𝓞 K)

def startingWeight (e : Coordinates K) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (v : V → 𝓞 K) (y : Y) : V → ℝ :=
  publicWeights q v W (readIdeal e q hq y.2)

def timedComposite (e : Coordinates K) (p : (Σ s, I s) → Ideal (𝓞 K))
    [∀ i, Fintype (𝓞 K ⧸ p i)] (hn : ∀ i, p i ≠ ⊥)
    (v : V → 𝓞 K) (y : Y) : V → (∀ s, I s) → ℝ :=
  compositeVector (required p v) (readRows e p hn y)

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ i, Fintype (𝓞 K ⧸ p i)] [Fintype T] in
theorem timedMarks_band (y : Y) (x : V) :
    timedMarks e P hN v y x = bandHits p P
      (fun i => readRows e (Sum.elim p P) (jointNe hn hN) y i +
        Ideal.Quotient.mk _ (v x)) := by
  funext i
  change residueHit (required P v) i (readRows e P hN y i) x =
    CellLaw.hit (fun j => (0 : 𝓞 K ⧸ P j)) i
      (readRows e P hN y i + Ideal.Quotient.mk (P i) (v x))
  simp only [residueHit,required,map_neg,CellLaw.hit,add_eq_zero_iff_eq_neg]

omit [Fintype T] in
theorem timedMarks_principal (y : Y) (x : V) (i : T) :
    timedMarks e P hN v y x i = principalHit e (hN i) y (v x) := by
  simp only [timedMarks,markVector,residueHit,required,readRows,principalHit,
    map_neg,add_eq_zero_iff_eq_neg,ideal_quotient_card]

omit [DecidableEq S] in
theorem TimedSamples.composite_weights (h : TimedSamples e Ω R l μ)
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j))) (d : ∀ s, I s)
    (hd : rowModulus p d ≠ ⊥) :
    ∀ᵐ y ∂unitMass μ,
      rowBillWeight e hq (Sum.elim p P) (jointNe hn hN) W hd (suffixExtra p P d) v y =
        compositeTest (required p v) (startingWeight e hq W v y) (readRows e p hn y) d ∧
      rowBillWeight e hq (Sum.elim p P) (jointNe hn hN) W hd (topExtra p P) v y =
        withMean (onRow (startingWeight e hq W v y) (timedComposite e p hn v y) d)
          (timedMarks e P hN v y) := by
  filter_upwards [h.principalHit_product p hn hp d hd] with y hy
  have he (x : V) : timedComposite e p hn v y x d = principalHit e hd y (v x) := by
    rw [timedComposite,compositeVector_add,hy]
    rfl
  constructor
  · funext x
    rw [compositeTest,onRow,restMark_add]
    change _ = startingWeight e hq W v y x * timedComposite e p hn v y x d * _
    rw [he]
    rfl
  · funext x
    rw [withMean,onRow,he,timedMarks_band p P hn hN v]
    rfl

omit [∀ s, DecidableEq (I s)] in
theorem prime_weights (y : Y) (i : T) :
    rowBillWeight e hq (Sum.elim p P) (jointNe hn hN) W (hN i) (averageExtra p P) v y =
      withMean (onRow (startingWeight e hq W v y) (timedMarks e P hN v y) i)
        (timedComposite e p hn v y) ∧
    rowBillWeight e hq (Sum.elim p P) (jointNe hn hN) W (hN i) (omittedExtra p P i) v y =
      primeTest (startingWeight e hq W v y) (timedMarks e P hN v y) i := by
  constructor
  · funext x
    rw [withMean,onRow,timedMarks_principal,timedComposite,allMark_add]
    rfl
  · funext x
    rw [primeTest,onRow,timedMarks_principal,timedMarks_band p P hn hN v]
    rfl

end SarnakK.OrdinaryLaw
