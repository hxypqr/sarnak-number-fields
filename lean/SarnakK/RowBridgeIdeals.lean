module

public import SarnakK.RowBridgeGeometry
public import SarnakK.RowBridgeTopTest
public import SarnakK.RowBridgeSuffixTest
public import SarnakK.LawEntropyGeometry

/-!
# The two dictionaries live on single ideal cosets
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open SarnakK.CellLaw
open scoped NumberField

variable {K V B : Type} [Field K] [NumberField K] [Fintype B]
    (v : V → 𝓞 K) (W : B → V → ℝ) (hW : ∀ a x, 0 ≤ W a x) (hm : ∀ x, (𝔼 a, W a x) ≤ 1)
variable {T : Type} [Fintype T] [DecidableEq T] (P : T → Ideal (𝓞 K))
    [∀ i, Fintype (𝓞 K ⧸ P i)]

theorem topRow_congruent (i : T) :
    CongruentRow (topRow (required P v) W hW hm i) v (P i) := by
  constructor
  · intro z x y hx hy
    have h (x : V) (hx : (topRow (required P v) W hW hm i).mark z x ≠ 0) :
        z i = required P v i x := by
      by_contra hn
      exact hx (ite_eq_right hn)
    simpa only [required,map_neg,neg_inj] using (h x hx).symm.trans (h y hy)
  · intro z x
    simp only [topRow,markVector,residueHit,ideal_quotient_card]
    split <;> simp

variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]

variable [∀ l, Nontrivial (𝓞 K ⧸ p l)]

theorem suffixRow_congruent (hp : Pairwise (fun i j => IsCoprime (p i) (p j)))
    (d : ∀ s, I s) : CongruentRow (suffixRow (required p v) W hW hm d) v (rowModulus p d) := by
  constructor
  · intro z x y hx hy
    refine Ideal.Quotient.eq.mpr (Ideal.mem_iInf.mpr fun s => Ideal.Quotient.eq.mp ?_)
    have h (x : V) (hx : (suffixRow (required p v) W hW hm d).mark z x ≠ 0) :
        z ⟨s,d s⟩ = required p v ⟨s,d s⟩ x := by
      by_contra hn
      apply hx
      dsimp only [suffixRow,compositeVector,selectedMark]
      exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hn)
    simpa only [required,map_neg,neg_inj] using (h x hx).symm.trans (h y hy)
  · intro z x
    rw [rowModulus_product p hp d,map_prod,Nat.cast_prod]
    dsimp only [suffixRow,compositeVector,selectedMark]
    refine Finset.prod_le_prod₀ (fun _ _ => by unfold CellLaw.hit; split <;> positivity)
      fun s _ => ?_
    rw [CellLaw.hit,ideal_quotient_card]
    split <;> simp

end SarnakK.RecordFit
