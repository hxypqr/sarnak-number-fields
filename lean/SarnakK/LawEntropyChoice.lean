module

public import SarnakK.LawEntropyRows
public import SarnakK.LawEntropyRecovery
public import SarnakK.LawEntropyRMS

/-!
# Averaging the input cost of a stage over its cell tuples

The probability of a tuple is the product of the normalized nominal
cell masses. The previous law, sites and word do not vary with the new
tuple. Thus the single loss to which the replacement estimate applies
is exactly the one left by transporting all the rows.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K V S : Type} [Field K] [NumberField K] [Fintype V] [Nonempty V]
    [Fintype S] [DecidableEq S] {J : S → Type} [∀ s, Fintype (J s)]
    [∀ s, DecidableEq (J s)] {I : ∀ s, J s → Type}
    [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)]
    [∀ s j, Nontrivial (I s j)]
    (q : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ q)]
    (p : Labels J I → Ideal (𝓞 K))
    [∀ l, Fintype (𝓞 K ⧸ p l)] [∀ l, Nontrivial (𝓞 K ⧸ p l)]

abbrev chooseLabel (j : ∀ s, J s) (l : Σ s, I s (j s)) : Labels J I :=
  ⟨l.1,⟨j l.1,l.2⟩⟩

abbrev chosenIdeals (j : ∀ s, J s) (l : Σ s, I s (j s)) : Ideal (𝓞 K) :=
  p (chooseLabel j l)

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
    [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)] [∀ s j, Nontrivial (I s j)]
    [∀ l, Fintype (𝓞 K ⧸ p l)] [∀ l, Nontrivial (𝓞 K ⧸ p l)] [NumberField K] in
theorem chosenIdeals_coprime (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (j : ∀ s, J s) : Pairwise (fun l m => IsCoprime (chosenIdeals p j l) (chosenIdeals p j m)) := by
  rintro ⟨s,i⟩ ⟨t,k⟩ h
  apply hp
  intro he
  obtain ⟨hst,hh⟩ := Sigma.mk.inj he
  change s = t at hst
  subst t
  apply h
  exact congrArg (Sigma.mk s) (eq_of_heq (Sigma.mk.inj (eq_of_heq hh)).2)

local notation "Y" => TimedOrbit K
variable {e : Coordinates K} {Ω : Set (Fin (Module.finrank ℚ K) → ℝ)}
    {R : ℕ → ℝ} {l : Filter ℕ} [l.NeBot]
    {μ : Measure (TimedOrbit K)} [IsFiniteMeasure μ]

set_option maxHeartbeats 2200000 in
theorem TimedSamples.cell_error_bound (h : TimedSamples e Ω R l μ)
    (hs : ∀ i, MeasurePreserving (timedShift e i) μ μ) (hμ : 0 < μ.real Set.univ)
    (hq : q ≠ ⊥) (hn : ∀ j, p j ≠ ⊥) (hc : ∀ j, IsCoprime q (p j))
    (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (x : ∀ s, J s → ℝ) (v : S → ℝ)
    (hv : ∀ s, 0 < v s) (hx : ∀ s j, 0 < x s j)
    (hm : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j)
    (hl : ∀ s j i, x s j ≤ (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ))
    (hi : ∀ s j i, (Ideal.absNorm (p ⟨s,⟨j,i⟩⟩) : ℝ) ≤ 2 * x s j)
    (hcell : ∀ s j, cellMass (I s) (x s) j ≤ (v s)⁻¹)
    (hsmall : ∑ s, (v s)⁻¹ ≤ 1/12)
    (W : (𝓞 K ⧸ q) → ℝ) (hw : ∀ b, 0 ≤ W b) (ht : (𝔼 b, W b) ≤ 1)
    (a : V → 𝓞 K) (g : Y → V → ℝ) (hg : Measurable g) (hb : ∀ y i, |g y i| ≤ 1)
    (loss : (∀ s, J s) → ℝ) {η δ : ℝ} (hη : 0 ≤ η) (hd : 0 ≤ δ)
    (hnew : ∀ j, Real.sqrt (loss j) ≤ Real.sqrt (η *
      penaltyError q (chosenIdeals p j) e μ hq (fun i => hn (chooseLabel j i)) W a g) + δ) :
    Real.sqrt (∑ j, tupleWeight I x j * loss j) ≤
      Real.sqrt η * Real.sqrt (wordError e μ q hq W a g) +
        (Real.sqrt η * Real.sqrt (4 * Real.sqrt (12 * ∑ s, (v s)⁻¹)) + δ) := by
  let G (j : ∀ s, J s) :=
    penaltyError q (chosenIdeals p j) e μ hq (fun i => hn (chooseLabel j i)) W a g
  have hG (j) : 0 ≤ G j :=
    integral_nonneg fun _ => Finset.expect_nonneg fun _ _ =>
      mul_nonneg (mul_nonneg (hw _) (Finset.expect_nonneg fun _ _ =>
        Finset.prod_nonneg fun _ _ => U_nonneg _ _ _)) (sq_nonneg _)
  have he : 0 ≤ wordError e μ q hq W a g :=
    integral_nonneg fun _ => Finset.expect_nonneg fun _ _ => mul_nonneg (hw _) (sq_nonneg _)
  obtain ⟨htot,hpos⟩ := tupleWeight_law (I := I) x hx fun s => (hv s).trans_le (hm s)
  refine rms_replacement _ hpos htot loss G hG hη hd he (by positivity) hnew ?_
  exact h.average_row_error q p hs hμ hq hn hc hp x v hv hx hm hl hi hcell hsmall W hw ht a g hg hb

end SarnakK.OrdinaryLaw
