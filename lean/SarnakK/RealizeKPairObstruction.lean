module

public import SarnakK.RealizeKPairBlocks
public import SarnakK.RaisingBridgeSmallKernel

/-!
# A small annihilator at the first missing coordinate

For a rectangular integer matrix whose row map misses a vector,
take the first initial segment on which this happens. The preceding
coordinates can still be matched arbitrarily. The row relation on
the enlarged segment can be chosen integral by bounded elimination.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.NilPair
open Malcev Matrix
open scoped Classical BigOperators

variable {I L : Type} [Fintype I] [Fintype L] {B n : ℕ}

theorem short_obstruction (A : Matrix I L ℤ) (hb : 2 ≤ B) (hn : n ≤ B)
    (hi : Fintype.card I ≤ n) (ha : ∀ i k, (A i k).natAbs ≤ B)
    (hf : ¬ Function.Surjective (integerRows A).mulVec) :
    ∃ z : I → ℤ, (∀ i, (z i).natAbs ≤ B^SmallKernel.exponent n) ∧
      (∃ i, z i ≠ 0) ∧ ∀ v : L → ℝ, ∑ i, (z i:ℝ) * (integerRows A *ᵥ v) i = 0 := by
  have hx : ¬ Function.Injective (fun x => x ᵥ* integerRows A) := fun h =>
    hf (Matrix.vecMul_injective_iff.mp h).mulVec_surjective
  unfold Function.Injective at hx
  push Not at hx
  obtain ⟨x,y,he,hn'⟩ := hx
  have hh : (x-y) ᵥ* integerRows A = 0 := by rw [Matrix.sub_vecMul,he,sub_self]
  have ht (k : L) : ∑ i, (A i k:ℝ)*(x-y) i = 0 := by
    simp only [mul_comm (A _ _:ℝ)]
    exact congrFun hh k
  have hne : ∃ i ∈ Finset.univ, (x-y) i ≠ 0 := by
    by_contra! heq
    exact hn' (sub_eq_zero.mp (funext fun i => heq i (Finset.mem_univ _)))
  rw [← Finset.card_univ] at hi
  obtain ⟨z,hz,⟨i,_,hzi⟩,heq⟩ := SmallKernel.exists_on (fun k i => A i k)
    (x-y) hb (hi.trans hn) hi (fun k i => ha i k) ht hne
  have hr : (fun i => (z i:ℝ)) ᵥ* integerRows A = 0 := by
    funext k
    change (∑ i, (z i:ℝ)*(A i k:ℝ)) = 0
    simp only [mul_comm (z _:ℝ)]
    exact_mod_cast heq k
  refine ⟨z,hz,⟨i,hzi⟩,fun v => ?_⟩
  change (fun i => (z i:ℝ)) ⬝ᵥ (integerRows A *ᵥ v) = 0
  rw [Matrix.dotProduct_mulVec,hr,zero_dotProduct]

def Covers (A : Matrix (Fin n) L ℤ) (k : ℕ) :=
  ∀ x : Fin n → ℝ, ∃ v, ∀ i : Fin n, i.val < k → (integerRows A *ᵥ v) i = x i

theorem first_missing (A : Matrix (Fin n) L ℤ)
    (hf : ¬ Function.Surjective (integerRows A).mulVec) :
    ∃ j : Fin n, Covers A j.val ∧ ¬ Covers A (j.val+1) := by
  suffices aux : ∀ k ≤ n, ¬ Covers A k → ∃ j : Fin n, Covers A j.val ∧ ¬ Covers A (j.val+1) by
    apply aux n le_rfl
    intro h
    apply hf
    intro x
    obtain ⟨v,hv⟩ := h x
    exact ⟨v,funext fun i => hv i i.isLt⟩
  intro k
  induction k with
  | zero => exact fun _ h => (h fun x => ⟨0,fun i hi => (Nat.not_lt_zero _ hi).elim⟩).elim
  | succ k ih =>
    intro hk h
    by_cases ht : Covers A k
    · exact ⟨⟨k,hk⟩,ht,h⟩
    exact ih (by omega) ht


theorem prefix_obstruction (A : Matrix (Fin n) L ℤ) (hb : 2 ≤ B) (hn : n ≤ B)
    (ha : ∀ i k, (A i k).natAbs ≤ B) (hf : ¬ Function.Surjective (integerRows A).mulVec) :
    ∃ j : Fin n, Covers A j.val ∧ ∃ z : Set.Iic j → ℤ,
      (∀ i, (z i).natAbs ≤ B^SmallKernel.exponent n) ∧ (∃ i, z i ≠ 0) ∧
      ∀ v : L → ℝ, ∑ i, (z i:ℝ) * (integerRows A *ᵥ v) i.val = 0 := by
  obtain ⟨j,hj,hj'⟩ := first_missing A hf
  let C : Matrix (Set.Iic j) L ℤ := Matrix.of fun i k => A i.val k
  have hx : ¬ Function.Surjective (integerRows C).mulVec := by
    intro h
    apply hj'
    intro x
    obtain ⟨v,hv⟩ := h (fun i => x i.val)
    exact ⟨v,fun i hi => congrFun hv ⟨i,Nat.le_of_lt_succ hi⟩⟩
  have hi : Fintype.card (Set.Iic j) ≤ n := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
      (Subtype.val : Set.Iic j → Fin n) Subtype.val_injective
  exact ⟨j,hj,short_obstruction C hb hn hi (fun i k => ha i.val k) hx⟩

end SarnakK.PrimeTransfer.MarkWave.NilPair
