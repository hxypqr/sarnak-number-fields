module

public import SarnakK.RowBridgeMarkedWeights
public import SarnakK.LawEntropyTransport
public import SarnakK.LawEntropyPeriod

/-!
# The anchor cost is exactly the upper entropy-word error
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
variable {V : Type} [Fintype V]
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    {q : Ideal (𝓞 K)} (hq : q ≠ ⊥) (hn : ∀ i, p i ≠ ⊥)
    (W : (𝓞 K ⧸ q) → ℝ) (v : V → 𝓞 K)

def siteTarget (μ : Measure Y) (v : V → 𝓞 K) (y : Y) (x : V) : ℝ :=
  prediction μ (v x : K) y

def anchorCost (e : Coordinates K) (μ : Measure Y) {q : Ideal (𝓞 K)} (hq : q ≠ ⊥)
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ p i)]
    (hn : ∀ i, p i ≠ ⊥) (W : (𝓞 K ⧸ q) → ℝ) (v : V → 𝓞 K)
    (A : Y → V → ℝ) (y : Y) : ℝ :=
  𝔼 d, loss (compositeTest (required p v) (startingWeight e hq W v y)
    (readRows e p hn y) d) (A y) (siteTarget μ v y)

set_option maxHeartbeats 1800000 in
theorem TimedSamples.anchor_cost [Fintype (𝓞 K ⧸ (q ⊓ ⨅ i, p i))]
    (h : TimedSamples e Ω R l μ) (hm : 0 < μ.real Set.univ)
    (hc : ∀ i, IsCoprime q (p i)) (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (hr : (q ⊓ ⨅ i, p i) ≠ ⊥) (A : Y → V → ℝ) (hA : Measurable A)
    (hb : ∀ y x, |A y x| ≤ 1) :
    Integrable (anchorCost e μ hq p hn W v A) (unitMass μ) ∧
    (∫ y, anchorCost e μ hq p hn W v A y ∂unitMass μ) =
      wordError e μ _ hr (combinedWeight q p hc hp W) v A := by
  let G := combinedWeight q p hc hp W
  let f (x : V) := siteSquare e μ hr G (v x) (fun y => A y x)
  have hi (x : V) : Integrable (f x) μ :=
    siteSquare_integrable e μ hr G _ _ ((measurable_pi_apply x).comp hA) (fun y => hb y x)
  have he : anchorCost e μ hq p hn W v A =ᵐ[unitMass μ] fun y => 𝔼 x, f x y := by
    filter_upwards [h.public_coherence q p hc hp hq hn hr] with y hy
    unfold anchorCost loss sites
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [← Finset.expect_mul,compositeTest_mean]
    dsimp only [f,siteSquare,G,combinedWeight]
    rw [hy]
    change _ * (A y x - prediction μ (v x : K) y)^2 =
      _ * (prediction μ (v x : K) y - A y x)^2
    rw [← neg_sub (prediction μ (v x : K) y) (A y x),neg_sq]
    rfl
  exact ⟨(unitMass_integrable hm (integrable_rows f hi)).congr he.symm,integral_congr_ae he⟩

end SarnakK.OrdinaryLaw
