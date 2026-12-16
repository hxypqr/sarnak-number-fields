module

public import SarnakK.RowBridgeSuffixTest
public import SarnakK.PrimeEnvelope

/-!
# Moving the residue demand from the origin to the observed site
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open SarnakK.CellLaw
open scoped NumberField

variable {K V : Type} [Field K] (v : V → 𝓞 K)
variable {S : Type} [Fintype S] [DecidableEq S] {I : S → Type}
    [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)]
    (p : (Σ s, I s) → Ideal (𝓞 K)) [∀ l, Fintype (𝓞 K ⧸ p l)]

omit [DecidableEq S] [∀ s, Fintype (I s)] [∀ s, DecidableEq (I s)] in
theorem compositeVector_add (z : ∀ l, 𝓞 K ⧸ p l) (x : V) (d : ∀ s, I s) :
    compositeVector (required p v) z x d =
      selectedMark (fun l => (0 : 𝓞 K ⧸ p l)) d
        (fun l => z l + Ideal.Quotient.mk (p l) (v x)) := by
  simp only [compositeVector,selectedMark,CellLaw.hit,required,map_neg,add_eq_zero_iff_eq_neg]

omit [DecidableEq S] in
theorem restMark_add (z : ∀ l, 𝓞 K ⧸ p l) (x : V) (d : ∀ s, I s) :
    restMark (fun l => required p v l x) d z =
      restMark (fun l => (0 : 𝓞 K ⧸ p l)) d
        (fun l => z l + Ideal.Quotient.mk (p l) (v x)) := by
  simp only [restMark,U,second,uFactor,CellLaw.hit,miss,required,map_neg,add_eq_zero_iff_eq_neg]

omit [∀ s, DecidableEq (I s)] in
theorem allMark_add (z : ∀ l, 𝓞 K ⧸ p l) (x : V) :
    common (compositeVector (required p v) z x) =
      allMark (fun l => (0 : 𝓞 K ⧸ p l))
        (fun l => z l + Ideal.Quotient.mk (p l) (v x)) :=
  Finset.expect_congr rfl fun d _ => compositeVector_add v p z x d

set_option maxHeartbeats 900000 in
theorem compositeTest_mean (W : V → ℝ) (z : ∀ l, 𝓞 K ⧸ p l) (x : V) :
    (𝔼 d, compositeTest (required p v) W z d x) =
      W x * ∏ s, L (fun i => (0 : 𝓞 K ⧸ p ⟨s,i⟩))
        (fun i => z ⟨s,i⟩ + Ideal.Quotient.mk _ (v x)) := by
  let F (s : S) (i : I s) := first (fun j => (0 : 𝓞 K ⧸ p ⟨s,j⟩)) i
    (fun j => z ⟨s,j⟩ + Ideal.Quotient.mk _ (v x))
  change _ = W x * ∏ s, 𝔼 i, F s i
  rw [← expect_prod_coords F,Finset.mul_expect]
  refine Finset.expect_congr rfl fun d _ => ?_
  rw [compositeTest,onRow,compositeVector_add,restMark_add]
  simp only [F,first,Finset.prod_mul_distrib,selectedMark,restMark,mul_assoc]

end SarnakK.RecordFit
