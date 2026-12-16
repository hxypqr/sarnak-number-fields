module

public import SarnakK.RowBridgeEncoded
public import SarnakK.RowBridgeIntegrate

/-!
# Lifting the finite joint fitting table to an upper sample law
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
variable [Fintype (𝓞 K ⧸ q)] (hd : ∀ d, rowModulus p d ≠ ⊥)

def sampleLoss (e : Coordinates K) (μ : Measure Y) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    (p : (Σ s, I s) → Ideal (𝓞 K)) (P : T → Ideal (𝓞 K))
    (hn : ∀ i, p i ≠ ⊥) (hN : ∀ i, P i ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) {m : Ideal (𝓞 K)} (hm : m ≠ ⊥)
    (G : (∀ i, 𝓞 K ⧸ Sum.elim p P i) → ℝ) (v : V → 𝓞 K) (w : Y → V → ℝ)
    (y : Y) : ℝ :=
  loss (rowBillWeight e hq (Sum.elim p P) (jointNe hn hN) W hm G v y)
    (w y) (siteTarget μ v y)

def RowLossBound {X : Type} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) (b : ℝ) : Prop :=
  Integrable f (unitMass μ) ∧ (∫ y, f y ∂unitMass μ) ≤ b

set_option maxHeartbeats 4200000 in
theorem TimedSamples.sample_fitting (h : TimedSamples e Ω R l μ)
    (hΩ : Bornology.IsBounded Ω) (hb : volume (frontier Ω) = 0) (hR : Tendsto R l atTop)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ) (hμ : 0 < μ.real Set.univ)
    (hq₁ : ∀ i, IsCoprime q (p i)) (hq₂ : ∀ i, IsCoprime q (P i))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hP : Pairwise (fun i j => IsCoprime (P i) (P j))) (hc : ∀ i j, IsCoprime (p i) (P j))
    (hA : Measurable A) {δ upper : ℝ}
    (table : HasFittingTable (required P v) (publicWeights q v W)
      (compositeVector (required p v)) (fun b => compositeTest (required p v)
        (publicWeights q v W b)) C F δ)
    (c : Y → (∀ j, I j) → J) (b : Y → T → J)
    (U N : (∀ j, I j) → ℝ) (G O : T → ℝ)
    (ha : RowLossBound μ (anchorCost e μ hq p hn W v A) upper)
    (hu : ∀ d, RowLossBound μ (sampleLoss e μ hq p P hn hN W (hd d) (suffixExtra p P d) v
      (fun y => C d (c y d))) (U d))
    (ht : ∀ d, RowLossBound μ (sampleLoss e μ hq p P hn hN W (hd d) (topExtra p P) v
      (fun y => C d (c y d))) (N d))
    (hg : ∀ i, RowLossBound μ (sampleLoss e μ hq p P hn hN W (hN i) (averageExtra p P) v
      (fun y => F i (b y i))) (G i))
    (ho : ∀ i, RowLossBound μ (sampleLoss e μ hq p P hn hN W (hN i) (omittedExtra p P i) v
      (fun y => F i (b y i))) (O i)) :
    let L := timedBill e hq P hN v (publicWeights q v W)
      (fittedSample p P W v C F E A hm e hq hn hN) (shiftedTarget e v (predictionWord μ))
    Integrable L μ ∧ (∫ y, L y ∂μ) ≤ μ.real Set.univ *
      (wordCost upper (𝔼 d, U d) (𝔼 d, N d) (𝔼 i, G i) (𝔼 i, O i) + δ) := by
  intro L
  obtain ⟨g,hg',hh⟩ := table
  have hi : Integrable L μ := h.fittedSample_integrable p P hq hn hN W v C F E A hm hΩ hb hR hA
  obtain ⟨ij,hj⟩ := h.unit_bands hn hN hs hμ hq hq₁ hq₂ hp hP hc g
  refine ⟨hi,integral_fitting hμ L (anchorCost e μ hq p hn W v A)
    (fun d => sampleLoss e μ hq p P hn hN W (hd d) (suffixExtra p P d) v (fun y => C d (c y d)))
    (fun d => sampleLoss e μ hq p P hn hN W (hd d) (topExtra p P) v (fun y => C d (c y d)))
    (fun i => sampleLoss e μ hq p P hn hN W (hN i) (averageExtra p P) v (fun y => F i (b y i)))
    (fun i => sampleLoss e μ hq p P hn hN W (hN i) (omittedExtra p P i) v (fun y => F i (b y i)))
    _ U N G O hi ha hu ht hg ho ⟨ij,hj.trans_le hg'⟩ ?_⟩
  filter_upwards [unitMass_ae (h.target_eq hΩ hb hR v),
    ae_all_iff.mpr (fun d => h.composite_weights p P hq hn hN W v hp d (hd d))] with y hy hrow
  have he (i : T) := prime_weights (e := e) p P hq hn hN W v y i
  simp only [L,timedBill,hy,sampleLoss,fun d => (hrow d).1,fun d => (hrow d).2,
    fun i => (he i).1,fun i => (he i).2]
  exact hh (readIdeal e q hq y.2) (readRows e p hn y) (readRows e P hN y)
    (A y) (siteTarget μ v y) (c y) (b y)

end SarnakK.OrdinaryLaw
