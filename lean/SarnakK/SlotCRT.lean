module

public import SarnakK.SlotWeights
public import SarnakK.IdealLaw
public import SarnakK.IdealPair

/-!
# The mixed prime-slot estimate on a complete ideal period

A single residue of the start determines the marks in every slot.
Conditioning on a fixed public residue still gives the product law
when all label ideals are distinct primes coprime to the public modulus.
There is no condition on equality of the rational primes below them.
-/

@[expose] public section
noncomputable section
namespace SarnakK.CellLaw
open scoped NumberField BigOperators Classical

abbrev Labels {S : Type} (J : S → Type) (I : ∀ s, J s → Type) := Σ s, Σ j, I s j

variable {S : Type} {J : S → Type} {I : ∀ s, J s → Type}

def splitResidues (Z : Labels J I → Type) :
    (∀ l, Z l) ≃ (∀ s j i, Z ⟨s, ⟨j, i⟩⟩) where
  toFun z s j i := z ⟨s, ⟨j, i⟩⟩
  invFun y l := y l.1 l.2.1 l.2.2
  left_inv z := by funext l; rcases l with ⟨s, j, i⟩; rfl
  right_inv _ := rfl

variable {K : Type} [Field K] [NumberField K]
  (q : Ideal (𝓞 K)) (p : Labels J I → Ideal (𝓞 K))
  (hinj : Function.Injective p) (hprime : ∀ l, (p l).IsPrime)
  (hpos : ∀ l, p l ≠ ⊥)

include hinj hprime hpos in
theorem label_coprime : Pairwise (fun l m => IsCoprime (p l) (p m)) := by
  intro l m h
  exact prime_ideal_coprime (hprime l) (hpos l) (hprime m) (hpos m) (hinj.ne h)

variable [Fintype S] [DecidableEq S] [∀ s, Fintype (J s)] [∀ s, DecidableEq (J s)]
  [∀ s j, Fintype (I s j)] [∀ s j, DecidableEq (I s j)] [∀ s j, Nontrivial (I s j)]
  [∀ l, Fintype (𝓞 K ⧸ p l)] [Fintype (𝓞 K ⧸ (q ⊓ ⨅ l, p l))]

/-- An arbitrary target residue at each label permits a translate of the
divisibility test. Taking all targets zero gives the divisor marks. -/
theorem period_mark_variance (hq : ∀ l, IsCoprime q (p l)) (a : 𝓞 K ⧸ q)
    (b : S → Bool) (x : ∀ s, J s → ℝ)
    (r : ∀ s j i, 𝓞 K ⧸ p ⟨s, ⟨j, i⟩⟩) (v : S → ℝ)
    (hv : ∀ s, 0 < v s) (hx : ∀ s j, 0 < x s j)
    (hm : ∀ s, v s ≤ ∑ j, cellMass (I s) (x s) j)
    (hl : ∀ s j i, x s j ≤ (Ideal.absNorm (p ⟨s, ⟨j, i⟩⟩) : ℝ))
    (hi : ∀ s j i, (Ideal.absNorm (p ⟨s, ⟨j, i⟩⟩) : ℝ) ≤ 2 * x s j)
    (hc : ∀ s, b s = true → ∀ j, cellMass (I s) (x s) j ≤ (v s)⁻¹)
    (hsmall : ∑ s, (v s)⁻¹ ≤ 1/12) :
    let crt := IdealLaw.crt q p hq (label_coprime p hinj hprime hpos)
    (𝔼 n : {n // (crt n).1 = a},
      ((∏ s, slot (b s) (slotWeights (I s) (x s)) (r s)
        (fun j i => (crt n.val).2 ⟨s, ⟨j, i⟩⟩)) - 1)^2) ≤ 12 * ∑ s, (v s)⁻¹ := by
  let _ : ∀ l, Nontrivial (𝓞 K ⧸ p l) :=
    fun l => Ideal.Quotient.nontrivial_iff.mpr (hprime l).ne_top
  let e := (IdealLaw.fiberEquiv q p hq (label_coprime p hinj hprime hpos) a).trans
    (splitResidues (fun l => 𝓞 K ⧸ p l))
  intro crt
  calc
    _ = 𝔼 z : (∀ s j i, 𝓞 K ⧸ p ⟨s, ⟨j, i⟩⟩),
        ((∏ s, slot (b s) (slotWeights (I s) (x s)) (r s) (z s)) - 1)^2 :=
      Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ ≤ _ := by
      refine nominal_mark_variance b x r v hv hx hm ?_ ?_ hc hsmall
      · intro s j i
        rw [ideal_quotient_card]
        exact hl s j i
      · intro s j i
        rw [ideal_quotient_card]
        exact hi s j i

end SarnakK.CellLaw
