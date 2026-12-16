module

public import SarnakK.LawEntropyAveraged
public import SarnakK.LawEntropyWeight

/-!
# Concatenating batches of slots

Use disjoint sums of the slot types. A choice in the concatenation
is equivalent to the pair of choices, and both probabilities and
weights multiply exactly.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

structure EntropySlots (K : Type) [Field K] where
  S : Type
  [finiteSlots : Fintype S]
  J : S → Type
  [finiteCells : ∀ s, Fintype (J s)]
  I : ∀ s, J s → Type
  [finiteLabels : ∀ s j, Fintype (I s j)]
  p : ∀ s j, I s j → Ideal (𝓞 K)
  [finiteResidues : ∀ s j i, Fintype (𝓞 K ⧸ p s j i)]
  x : ∀ s, J s → ℝ
  [twoLabels : ∀ s j, Nontrivial (I s j)]
  [twoResidues : ∀ s j i, Nontrivial (𝓞 K ⧸ p s j i)]
  v : S → ℝ
  nonzero : ∀ s j i, p s j i ≠ ⊥
  mass_pos : ∀ s, 0 < v s
  norm_pos : ∀ s j, 0 < x s j
  mass_le : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j
  lower : ∀ s j i, x s j ≤ (Fintype.card (𝓞 K ⧸ p s j i) : ℝ)
  upper : ∀ s j i, (Fintype.card (𝓞 K ⧸ p s j i) : ℝ) ≤ 2 * x s j
  small_cell : ∀ s j, cellMass (I s) (x s) j ≤ (v s)⁻¹

attribute [instance] EntropySlots.finiteSlots EntropySlots.finiteCells
  EntropySlots.finiteLabels EntropySlots.finiteResidues
  EntropySlots.twoLabels EntropySlots.twoResidues

variable {K : Type} [Field K] (A B : EntropySlots K)

abbrev EntropySlots.Tuple := ∀ s, A.J s

abbrev EntropySlots.ideals (l : Labels A.J A.I) : Ideal (𝓞 K) := A.p l.1 l.2.1 l.2.2

theorem EntropySlots.ne (l : Labels A.J A.I) : A.ideals l ≠ ⊥ :=
  A.nonzero _ _ _

def EntropySlots.prob : A.Tuple → ℝ := tupleWeight A.I A.x

def EntropySlots.mark (j : A.Tuple) (y : 𝓞 K) : ℝ :=
  ∏ s, L (fun i => (0 : 𝓞 K ⧸ A.p s (j s) i))
    (fun i => Ideal.Quotient.mk (A.p s (j s) i) y)

abbrev EntropySlots.concat : EntropySlots K where
  S := A.S ⊕ B.S
  J := Sum.elim A.J B.J
  finiteCells := Sum.rec A.finiteCells B.finiteCells
  I := Sum.rec A.I B.I
  finiteLabels := Sum.rec A.finiteLabels B.finiteLabels
  p := Sum.rec A.p B.p
  finiteResidues := Sum.rec A.finiteResidues B.finiteResidues
  x := Sum.rec A.x B.x
  twoLabels := Sum.rec A.twoLabels B.twoLabels
  twoResidues := Sum.rec A.twoResidues B.twoResidues
  v := Sum.rec A.v B.v
  nonzero := Sum.rec A.nonzero B.nonzero
  mass_pos := Sum.rec A.mass_pos B.mass_pos
  norm_pos := Sum.rec A.norm_pos B.norm_pos
  mass_le := Sum.rec A.mass_le B.mass_le
  lower := Sum.rec A.lower B.lower
  upper := Sum.rec A.upper B.upper
  small_cell := Sum.rec A.small_cell B.small_cell

def EntropySlots.join : A.Tuple × B.Tuple ≃ (A.concat B).Tuple :=
  (Equiv.sumPiEquivProdPi (A.concat B).J).symm

theorem EntropySlots.prob_join (i : A.Tuple) (j : B.Tuple) :
    (A.concat B).prob (A.join B (i,j)) = A.prob i * B.prob j := by
  unfold prob tupleWeight
  rw [Fintype.prod_sum_type]
  rfl

theorem EntropySlots.mark_join (i : A.Tuple) (j : B.Tuple) (y : 𝓞 K) :
    (A.concat B).mark (A.join B (i,j)) y = A.mark i y * B.mark j y := by
  unfold mark
  rw [Fintype.prod_sum_type]
  rfl

abbrev EntropySlots.empty (K : Type) [Field K] : EntropySlots K where
  S := Empty
  J := fun s => nomatch s
  finiteCells := fun s => nomatch s
  I := fun s => nomatch s
  finiteLabels := fun s => nomatch s
  p := fun s => nomatch s
  finiteResidues := fun s => nomatch s
  x := fun s => nomatch s
  twoLabels := fun s => nomatch s
  twoResidues := fun s => nomatch s
  v := fun s => nomatch s
  nonzero := fun s => nomatch s
  mass_pos := fun s => nomatch s
  norm_pos := fun s => nomatch s
  mass_le := fun s => nomatch s
  lower := fun s => nomatch s
  upper := fun s => nomatch s
  small_cell := fun s => nomatch s

def EntropySlots.nil (K : Type) [Field K] : (empty K).Tuple := fun s => nomatch s

theorem EntropySlots.empty_prob (K : Type) [Field K] :
    (empty K).prob (nil K) = 1 := by
  unfold prob tupleWeight
  exact Finset.prod_eq_one fun s _ => nomatch s

theorem EntropySlots.empty_mark (K : Type) [Field K] (y : 𝓞 K) :
    (empty K).mark (nil K) y = 1 := by
  exact Finset.prod_eq_one fun s _ => nomatch s

end SarnakK.OrdinaryLaw
