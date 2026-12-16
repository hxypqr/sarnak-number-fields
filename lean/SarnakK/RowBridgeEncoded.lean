module

public import SarnakK.RowBridgeAnchor
public import SarnakK.RowBridgeBillIntegral
public import SarnakK.RowBridgeJointFit

/-!
# Recording only the suffix residues and the chosen upper word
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
variable [Fintype V] [DecidableEq T] {J : Type} [Fintype J] [Nonempty J]
    (C : (∀ s, I s) → J → V → ℝ) (F : T → J → V → ℝ)
    (E : Finset (V → ℝ)) (A : TimedOrbit K → V → ℝ) (hm : ∀ y, A y ∈ E)

abbrev RowCode (p : (Σ s, I s) → Ideal (𝓞 K)) (E : Finset (V → ℝ)) :=
  (∀ i, 𝓞 K ⧸ p i) × ↥E

def rowCode (e : Coordinates K) (p : (Σ s, I s) → Ideal (𝓞 K)) (hn : ∀ i, p i ≠ ⊥)
    (E : Finset (V → ℝ)) (A : Y → V → ℝ) (hm : ∀ y, A y ∈ E) (y : Y) : RowCode p E :=
  (readRows e p hn y,⟨A y,hm y⟩)

def storedRows (b : 𝓞 K ⧸ q) (j : RowCode p E) : V → T → ℝ :=
  let w := publicWeights q v W b
  recordRows (required P v) w (compositeVector (required p v) j.1)
    (compositeTest (required p v) w j.1) j.2.val C (fun i _ => F i)

def fittedRows (b : 𝓞 K ⧸ q) (j : RowCode p E) (z : ∀ i, 𝓞 K ⧸ P i) : V → T → ℝ :=
  let w := publicWeights q v W b
  actualRows (required P v) w (compositeVector (required p v) j.1)
    (compositeTest (required p v) w j.1) j.2.val C (fun i _ => F i) z

def fittedSample (e : Coordinates K) (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥)
    (hN : ∀ i, P i ≠ ⊥) (y : Y) : V → T → ℝ :=
  fittedRows p P W v C F E (readIdeal e q hq y.2)
    (rowCode e p hn E A hm y) (readRows e P hN y)

omit [∀ i, Fintype (𝓞 K ⧸ p i)] [DecidableEq S]
  [∀ s, DecidableEq (I s)] in
theorem rowCode_atoms (hA : Measurable A) (j : RowCode p E) :
    MeasurableSet {y | rowCode e p hn E A hm y = j} := by
  have h (w : ↥E) : MeasurableSet {y | (⟨A y,hm y⟩ : ↥E) = w} := by
    have he : {y | (⟨A y,hm y⟩ : ↥E) = w} = A ⁻¹' {w.val} := by
      ext y
      exact Subtype.ext_iff
    rw [he]
    exact hA (measurableSet_singleton _)
  exact record_atoms (measurableSet_readRows e p hn) h j

omit [NumberField K] [Fintype T] [DecidableEq T] in
theorem storedRows_bound (hF : ∀ i j x, |F i j x| ≤ 1) (b : 𝓞 K ⧸ q) (j : RowCode p E)
    (x : V) (i : T) : |storedRows p P W v C F E b j x i| ≤ 1 :=
  recordRows_bound _ _ _ _ _ _ _ (fun i _ => hF i) x i

omit [Fintype T] [DecidableEq T] in
theorem storedRows_hit (y : Y) (x : V) (i : T) (hx : timedMarks e P hN v y x i ≠ 0) :
    storedRows p P W v C F E (readIdeal e q hq y.2) (rowCode e p hn E A hm y) x i =
      fittedSample p P W v C F E A hm e hq hn hN y x i :=
  recordRows_hit (required P v) (publicWeights q v W (readIdeal e q hq y.2))
    (compositeVector (required p v) (readRows e p hn y))
    (compositeTest (required p v) (publicWeights q v W (readIdeal e q hq y.2)) (readRows e p hn y))
    (A y) C (fun j _ => F j) (readRows e P hN y) x i hx

variable [Fintype (𝓞 K ⧸ q)]

set_option maxHeartbeats 1300000 in
theorem TimedSamples.fittedSample_integrable (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0) (hR : Tendsto R l atTop)
    (hA : Measurable A) :
    Integrable (timedBill e hq P hN v (publicWeights q v W)
      (fittedSample p P W v C F E A hm e hq hn hN) (shiftedTarget e v (predictionWord μ))) μ :=
  h.table_integrable hΩ hb hR hq hN v (publicWeights q v W) (rowCode e p hn E A hm)
    (rowCode_atoms p hn E A hm hA) (fittedRows p P W v C F E)

end SarnakK.OrdinaryLaw
