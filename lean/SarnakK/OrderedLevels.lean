module

public import SarnakK.MarkSquare

/-!
# Repeated lowering and selection of the second prime box

An ordered first list may have repetitions. Only its underlying prime
ideals must be disjoint from those of the second family. The result
at any height retains the normalization of the original pairing.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

theorem orderedMass_one_mul (P Q : Finset (𝓞 K))
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p}) :
    ∀ p ∈ P, ∀ n, orderedMass Q 1 (p*n) = orderedMass Q 1 n := by
  rw [orderedMass_one_eq_weightedMark]
  exact fun p h => weightedMark_mul Q _ hq (hp p h) (hd p h)

theorem lower_iterate_support (P : Finset (𝓞 K)) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (S : Finset (𝓞 K)) (A : 𝓞 K → ℂ) (ha : ∀ n ∉ S, A n = 0) (j : ℕ) :
    ∀ n ∉ (preimages P)^[j] S, (lower P)^[j] A n = 0 := by
  induction j with
  | zero => exact ha
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact lower_support P hp _ _ ih

theorem ordered_lowering (P Q : Finset (𝓞 K))
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    (S : Finset (𝓞 K)) (A : 𝓞 K → ℂ) (ha : ∀ n ∉ S, A n = 0) (i j : ℕ) :
    harmonic S (level P (orderedMass Q 1) (i+j)) A =
      harmonic ((preimages P)^[j] S) (level P (orderedMass Q 1) i) ((lower P)^[j] A) := by
  induction j generalizing i with
  | zero => rfl
  | succ j ih =>
    rw [show i + (j+1) = i + 1 + j by omega,ih,
      Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact trlevels P hp _ (orderedMass_one_mul P Q hp hq hd) _ _
      (lower_iterate_support P hp S A ha j) i

/-- The second prime box for the terminal bound may be chosen after
the test and the entire first ordered list have been fixed. -/
theorem select_second_piece {ι : Type} (S P : Finset (𝓞 K)) (I : Finset ι)
    (Q : ι → Finset (𝓞 K)) (hI : I.Nonempty) (hne : ∀ i ∈ I, (Q i).Nonempty)
    (hd : Set.PairwiseDisjoint (↑I) Q)
    (hq : ∀ p ∈ I.biUnion Q, Prime (Ideal.span {p})) (A : 𝓞 K → ℂ) (j : ℕ) :
    ∃ i ∈ I, (harmonic S (level P (orderedMass (I.biUnion Q) 1) j) A).re ≤
      (harmonic S (level P (orderedMass (Q i) 1) j) A).re := by
  have he (R : Finset (𝓞 K)) :
      level P (orderedMass R 1) j = level R (orderedMass P j) 1 := by
    funext n
    unfold level
    exact mul_right_comm _ _ _
  obtain ⟨i,hi,h⟩ := select_mark_piece S I Q hI hne hd hq (orderedMass P j) A
  refine ⟨i,hi,?_⟩
  rw [he,he]
  exact h

end SarnakK.PrimeTransfer
