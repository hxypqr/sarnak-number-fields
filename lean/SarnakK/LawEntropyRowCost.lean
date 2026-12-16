module

public import SarnakK.LawEntropyBill
public import SarnakK.RowBridgeBands
public import SarnakK.RowBridgeExtra
public import SarnakK.RowBridgeJointFit

/-!
# The four transferred losses in the record estimate

The first and third losses use the suffix labels only. The other
two use the top band only. Their common lower selector and its law
are fixed before a suffix is drawn.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit
open scoped Classical BigOperators

variable {K S T J : Type} [Field K] [NumberField K]
    [Fintype S] [DecidableEq S] {I : S → Type} [∀ s, Fintype (I s)]
    [∀ s, DecidableEq (I s)] [Fintype T] [DecidableEq T] [Fintype J]
    {q : Ideal (𝓞 K)}
local notation "Y" => TimedOrbit K

def rowWordCost (e : Coordinates K) (ρ : Measure Y) (hq : q ≠ ⊥)
    (p : (Σ s, I s) → Ideal (𝓞 K)) (P : T → Ideal (𝓞 K))
    [∀ l, Fintype (𝓞 K ⧸ p l)] [∀ i, Fintype (𝓞 K ⧸ P i)]
    (hn : ∀ l, p l ≠ ⊥) (hN : ∀ i, P i ≠ ⊥) (W : (𝓞 K ⧸ q) → ℝ)
    (u : J → 𝓞 K) (g : Y → J → ℝ) (η upper : ℝ) : ℝ :=
  wordCost upper
    (𝔼 d, η * extraError e ρ hq (Sum.elim p P) (jointNe hn hN) W (suffixExtra p P d) u g)
    (𝔼 _d : (∀ s, I s), η * extraError e ρ hq (Sum.elim p P) (jointNe hn hN) W
      (topExtra p P) u g)
    (𝔼 _i : T, η * extraError e ρ hq (Sum.elim p P) (jointNe hn hN) W (averageExtra p P) u g)
    (𝔼 i, η * extraError e ρ hq (Sum.elim p P) (jointNe hn hN) W (omittedExtra p P i) u g)

theorem wordCost_sum {B : Type} [Fintype B] (α upper comp tail top rest : B → ℝ)
    {u c t a r : ℝ} (hu : ∑ i, α i * upper i ≤ u) (hc : ∑ i, α i * comp i ≤ c)
    (ht : ∑ i, α i * tail i ≤ t) (ha : ∑ i, α i * top i ≤ a)
    (hr : ∑ i, α i * rest i ≤ r) :
    ∑ i, α i * wordCost (upper i) (comp i) (tail i) (top i) (rest i) ≤ wordCost u c t a r := by
  have he (i) : α i * wordCost (upper i) (comp i) (tail i) (top i) (rest i) =
      wordCost (α i * upper i) (α i * comp i) (α i * tail i) (α i * top i) (α i * rest i) := by
    unfold wordCost
    ring
  simp only [he]
  simp only [wordCost,Finset.sum_add_distrib,← Finset.mul_sum]
  linarith only [hu,hc,ht,ha,hr]

end SarnakK.OrdinaryLaw
