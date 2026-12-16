module

public import SarnakK.LawEntropyState
public import SarnakK.LawEntropyAdvance

/-!
# Passing a certified dictionary to the next window

The successor state is determined by the old state and the chosen
cells. Its period is the combined ideal, its weight is the product
prescribed by the two-hit rule, and its budget includes the full public
record. No assumptions on the new weight or dictionary are required.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K S : Type} [Field K] [NumberField K] [Fintype S] [DecidableEq S]
    {I : S → Type} [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    [∀ s, Nontrivial (I s)] {p : (Σ s, I s) → Ideal (𝓞 K)}
    [∀ l, Fintype (𝓞 K ⧸ p l)] [∀ l, Nontrivial (𝓞 K ⧸ p l)]
    {e : Coordinates K} {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {A : EntropyState e R U} {η : ℝ}

omit [DecidableEq S] [∀ s, DecidableEq (I s)] [∀ s, Nontrivial (I s)]
    [∀ l, Fintype (𝓞 K ⧸ p l)] [∀ l, Nontrivial (𝓞 K ⧸ p l)] in
theorem EntropyState.period_ne (A : EntropyState e R U)
    (hn : ∀ l, p l ≠ ⊥) (hc : ∀ l, IsCoprime A.q (p l))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    A.q ⊓ ⨅ l, p l ≠ ⊥ := by
  rw [IdealLaw.level_eq_product A.q p hc hp]
  exact mul_ne_zero A.ne (Finset.prod_ne_zero_iff.mpr fun l _ => hn l)

def RowExtension.successor (B : RowExtension A p η)
    (hn : ∀ l, p l ≠ ⊥) (hc : ∀ l, IsCoprime A.q (p l))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (N : S → ℝ) (hN : ∀ s i, (Ideal.absNorm (p ⟨s,i⟩) : ℝ) ≤ N s)
    (θ : ℝ) : EntropyState e R U where
  toEntropyWindow := B.target
  q := A.q ⊓ ⨅ l, p l
  ne := A.period_ne hn hc hp
  W := combinedWeight A.q p hc hp A.W
  cap := A.cap * ∏ s, weightCap p N s
  budget := nextCost A.q p θ A.budget
  nonneg := combinedWeight_nonneg A.q p hc hp A.W A.nonneg
  bound := combinedWeight_bound A.q p hc hp A.W A.cap_nonneg A.bound N (fun s i => by
    rw [ideal_quotient_card]
    exact hN s i)
  mean := by
    let _ := quotientAlphabet A.ne
    let _ := quotientAlphabet (A.period_ne hn hc hp)
    exact (combinedWeight_mean A.q p hc hp A.W).trans_le A.mean
  invariant := combinedWeight_unit A.q p hc hp A.W A.invariant

set_option maxHeartbeats 3000000 in
theorem RowExtension.extend_word (B : RowExtension A p η)
    (hn : ∀ l, p l ≠ ⊥) (hc : ∀ l, IsCoprime A.q (p l))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (N : S → ℝ) (hN : ∀ s i, (Ideal.absNorm (p ⟨s,i⟩) : ℝ) ≤ N s)
    {θ : ℝ} (hθ : 0 < θ) (hR : Tendsto R (U : Filter ℕ) atTop)
    (w : EntropyWord A) :
    ∃ w' : EntropyWord (B.successor hn hc hp N hN θ),
      Real.sqrt w'.error ≤
        Real.sqrt (η * penaltyError A.q p e A.law A.ne hn A.W A.site w.pick) +
          nextError p N (Fintype.card B.target.V) A.cap θ A.budget := by
  let _ := quotientAlphabet A.ne
  let _ := quotientAlphabet (A.period_ne hn hc hp)
  let _ : ∀ d, Fintype (𝓞 K ⧸ rowModulus p d) := fun d => quotientAlphabet (B.rows d).ne
  obtain ⟨D,hD,hcost,hb,g,hg,hmem,herr⟩ :=
    B.target.sampled.advance_dictionary A.q p hc hp
      B.target.bounded B.target.boundary hR B.target.positive A.sampled A.bounded A.positive
      A.ne hn (A.period_ne hn hc hp) B.multiplier B.target.site A.site
      B.inside B.rows B.target.injective B.separate A.W A.cap_nonneg A.nonneg A.bound A.mean
      A.invariant N hN B.size hθ w.words w.nonempty w.cost w.bound w.pick w.measurable w.mem
  exact ⟨⟨D,hD,hcost,hb,g,hg,hmem⟩,herr⟩

end SarnakK.OrdinaryLaw
