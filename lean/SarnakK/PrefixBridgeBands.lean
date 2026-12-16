module

public import SarnakK.LawEntropyRecords
public import SarnakK.BallSupply
public import SarnakK.IdealPair

/-!
# The actual common pool of top primes

The pool is the union of the principal ideals of all candidate
generators. The injectivity and primality needed for the common
residue law follow from the same supply used by amplification.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField Hecke CellLaw
open scoped Classical BigOperators

variable {K B : Type} [Field K] [NumberField K] [Fintype B]
    (P : BallSupply K) (N : B → ℕ)

def prefixPool : Finset (Ideal (𝓞 K)) :=
  Finset.univ.biUnion fun b => (P.T (N b)).image fun x => Ideal.span {x}

theorem prefixPool_covered (i : ↥(prefixPool P N)) :
    ∃ b, ∃ t : ↥(P.T (N b)), principalRow (P.T (N b)) t = i.val := by
  obtain ⟨b,_,h⟩ := Finset.mem_biUnion.mp i.property
  obtain ⟨x,hx,he⟩ := Finset.mem_image.mp h
  exact ⟨b,⟨x,hx⟩,he⟩

theorem prefixPool_prime (i : ↥(prefixPool P N)) : Prime i.val := by
  obtain ⟨b,t,ht⟩ := prefixPool_covered P N i
  rw [← ht]
  exact (P.bounds _ t.val t.property).1

def prefixBands (hne : ∀ b, Nonempty ↥(P.T (N b))) : EntropyBands K B where
  pool := prefixPool P N
  T b := P.T (N b)
  nonempty := hne
  ne i := (prefixPool_prime P N i).ne_zero
  pair := by
    intro i j h
    have hi := prefixPool_prime P N i
    have hj := prefixPool_prime P N j
    exact prime_ideal_coprime (Ideal.isPrime_of_prime hi) hi.ne_zero
      (Ideal.isPrime_of_prime hj) hj.ne_zero (fun he => h (Subtype.ext he))
  member b i := Finset.mem_biUnion.mpr
    ⟨b,Finset.mem_univ b,Finset.mem_image.mpr ⟨i.val,i.property,rfl⟩⟩
  injective b _ _ h := Subtype.ext (P.inj (N b) (Subtype.property _) (Subtype.property _) h)

variable (S : EntropySlots K)

omit [NumberField K] in
theorem EntropySlots.prefix_tuple : Nonempty S.Tuple := by
  by_contra! hn
  have hs := S.law.1
  simp at hs

omit [NumberField K] in
theorem EntropySlots.prefix_chosen (l : Labels S.J S.I) :
    ∃ b : S.Tuple, ∃ i, chooseLabel b i = l := by
  obtain ⟨s,j,i⟩ := l
  obtain ⟨a⟩ := S.prefix_tuple
  let b : S.Tuple := Function.update a s j
  have hs : b s = j := Function.update_self _ _ _
  suffices ∃ i' : S.I s (b s), (⟨b s,i'⟩ : Σ t, S.I s t) = ⟨j,i⟩ by
    obtain ⟨i',hi'⟩ := this
    exact ⟨b,⟨s,i'⟩,congrArg (Sigma.mk s) hi'⟩
  rw [hs]
  exact ⟨i,rfl⟩

end SarnakK.OrdinaryLaw
