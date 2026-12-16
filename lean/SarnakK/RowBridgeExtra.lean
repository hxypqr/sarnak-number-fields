module

public import SarnakK.RowBridgeSlots
public import SarnakK.LawEntropyGeometry
public import SarnakK.PrefixBridgeResidue
public import SarnakK.RecordFit

/-!
# Four extra weights on the common suffix and top modulus
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField RecordFit CellLaw
open scoped Classical BigOperators

variable {K T : Type} [Field K] [Fintype T]
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]
    (P : T → Ideal (𝓞 K)) [∀ i, Fintype (𝓞 K ⧸ P i)]

def suffixExtra (d : ∀ s, I s) (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) : ℝ :=
  restMark (fun l => (0 : 𝓞 K ⧸ p l)) d (fun l => z (.inl l))

def averageExtra (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) : ℝ :=
  allMark (fun l => (0 : 𝓞 K ⧸ p l)) (fun l => z (.inl l))

def bandHits (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) (i : T) : ℝ :=
  CellLaw.hit (fun j => (0 : 𝓞 K ⧸ P j)) i (z (.inr i))

def topExtra (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) : ℝ := common (bandHits p P z)

def omittedExtra (i : T) (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) : ℝ := 1 + others (bandHits p P z) i

omit [Fintype T] [DecidableEq S] [∀ i, Fintype (𝓞 K ⧸ P i)] in
theorem suffixExtra_nonneg [∀ l, Nontrivial (𝓞 K ⧸ p l)] (d : ∀ s, I s) (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) :
    0 ≤ suffixExtra p P d z :=
  restMark_nonneg _ d _

omit [Fintype T] [∀ s, DecidableEq (I s)] [∀ i, Fintype (𝓞 K ⧸ P i)] in
theorem averageExtra_nonneg (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) : 0 ≤ averageExtra p P z :=
  allMark_nonneg _ _

omit [Fintype T] [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ l, Fintype (𝓞 K ⧸ p l)] in
theorem bandHits_nonneg (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) (i : T) : 0 ≤ bandHits p P z i := by
  unfold bandHits CellLaw.hit
  split <;> positivity

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ l, Fintype (𝓞 K ⧸ p l)] in
theorem topExtra_nonneg (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) : 0 ≤ topExtra p P z :=
  Finset.expect_nonneg fun i _ => bandHits_nonneg p P z i

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ l, Fintype (𝓞 K ⧸ p l)] in
theorem omittedExtra_nonneg (i : T) (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) : 0 ≤ omittedExtra p P i z := by
  refine add_nonneg zero_le_one (Finset.expect_nonneg fun j _ => ?_)
  split
  · exact le_rfl
  · exact bandHits_nonneg p P z j

variable {a : 𝓞 K}

omit [Fintype T] [DecidableEq S] [∀ i, Fintype (𝓞 K ⧸ P i)] in
theorem suffixExtra_dilate (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (d : ∀ s, I s) (ha : Ideal.span {a} = rowModulus p d) (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) :
    suffixExtra p P d (fun i => Ideal.Quotient.mk (Sum.elim p P i) a * z i) =
      suffixExtra p P d z := by
  refine Finset.prod_congr rfl fun s _ => ?_
  refine U_coprime (fun i => p ⟨s,i⟩) (d s) a (fun i => z (.inl ⟨s,i⟩)) ?_
  intro i hi
  rw [ha]
  exact rowModulus_extra p hp d s i hi.symm

omit [Fintype T] [∀ s, DecidableEq (I s)] [∀ i, Fintype (𝓞 K ⧸ P i)] in
theorem averageExtra_dilate (hc : ∀ l, IsCoprime (p l) (Ideal.span {a})) (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) :
    averageExtra p P (fun i => Ideal.Quotient.mk (Sum.elim p P i) a * z i) =
      averageExtra p P z :=
  allMark_congr (fun l => (0 : 𝓞 K ⧸ p l)) _ _ fun l => prefix_zero_iff (hc l) _

omit [Fintype T] [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ l, Fintype (𝓞 K ⧸ p l)] in
theorem bandHits_dilate (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) (i : T) (hc : IsCoprime (P i) (Ideal.span {a})) :
    bandHits p P (fun j => Ideal.Quotient.mk (Sum.elim p P j) a * z j) i =
      bandHits p P z i := by
  dsimp only [bandHits,CellLaw.hit,Sum.elim_inr]
  simp only [prefix_zero_iff hc]

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ l, Fintype (𝓞 K ⧸ p l)] in
theorem topExtra_dilate (hc : ∀ i, IsCoprime (P i) (Ideal.span {a})) (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) :
    topExtra p P (fun i => Ideal.Quotient.mk (Sum.elim p P i) a * z i) =
      topExtra p P z :=
  Finset.expect_congr rfl fun i _ => bandHits_dilate p P z i (hc i)

omit [Fintype S] [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
  [∀ l, Fintype (𝓞 K ⧸ p l)] in
theorem omittedExtra_dilate (hp : Pairwise (fun i j => IsCoprime (P i) (P j)))
    (i : T) (ha : Ideal.span {a} = P i) (z : ∀ i, 𝓞 K ⧸ Sum.elim p P i) :
    omittedExtra p P i (fun j => Ideal.Quotient.mk (Sum.elim p P j) a * z j) =
      omittedExtra p P i z := by
  refine congrArg (1 + ·) (Finset.expect_congr rfl fun j _ => ?_)
  by_cases h : i = j
  · rw [ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h]
  exact bandHits_dilate p P z j (by rw [ha]; exact hp (Ne.symm h))

end SarnakK.OrdinaryLaw
