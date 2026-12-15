module

public import SarnakK.FormInterpolation

/-!
# A bounded set of determining directions

Zero on a coordinate grid of side d+1 implies zero on the full integer
lattice for forms of degree d. The coordinates outside the grid may be
negative. This is used only to test the leading part of a difference.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Forms
open Polynomial
open scoped Classical BigOperators

variable {R ι : Type} [CommRing R] {d : ℕ} {f : R → ℝ}

theorem line_zero (hf : Integral d f) (z x : R)
    (h : ∀ n : ℕ, n ≤ d → f (z + n • x) = 0) (t : ℤ) :
    f (z + t • x) = 0 := by
  let r := t.natAbs
  let w := z + t • x
  obtain ⟨P,hP,_,he⟩ := line_polynomial hf w x
  have hzero (n : ℕ) : f (z + n • x) = 0 := by
    obtain ⟨Q,hQ,_,hq⟩ := line_polynomial hf z x
    have hid : Q = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
        (f := fun i : Fin (d+1) => (i.val : ℝ)) ?_ ?_ ?_
      · intro a b hab
        exact Fin.ext (Nat.cast_injective hab)
      · intro i
        rw [hq]
        exact h _ (Nat.le_of_lt_succ i.isLt)
      · rw [Fintype.card_fin]
        exact Nat.lt_succ_of_le hQ
    rw [← hq, hid, eval_zero]
  have hid : P = 0 := by
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
      (f := fun i : Fin (d+1) => ((r + i.val : ℕ) : ℝ)) ?_ ?_ ?_
    · intro a b hab
      exact Fin.ext (Nat.add_left_cancel (Nat.cast_injective hab))
    · intro i
      rw [he]
      let n := (t + (r : ℤ) + i.val).toNat
      have hn : (n : ℤ) = t + ((r + i.val : ℕ) : ℤ) := by
        unfold n r
        omega
      have hw : w + (r + i.val) • x = z + n • x := by
        have hh := congrArg (fun a : ℤ => a • x) hn
        simp only [add_smul, natCast_zsmul] at hh
        rw [hh, ← add_assoc, add_smul]
      rw [hw]
      exact hzero n
    · rw [Fintype.card_fin]
      exact Nat.lt_succ_of_le hP
  simpa only [hid, eval_zero, zero_smul, add_zero] using (he 0).symm

theorem grid_extension (hf : Integral d f) (b : ι → R) (s : Finset ι) (z : R)
    (h : ∀ n : ι → ℕ, (∀ i ∈ s, n i ≤ d) → f (z + ∑ i ∈ s, n i • b i) = 0)
    (t : ι → ℤ) : f (z + ∑ i ∈ s, t i • b i) = 0 := by
  induction s using Finset.induction_on generalizing z with
  | empty => simpa using h (fun _ => 0) (by simp)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_comm (t a • b a), ← add_assoc]
    refine line_zero hf _ _ ?_ (t a)
    intro k hk
    rw [add_right_comm]
    refine ih _ ?_
    intro n hn
    have hu : ∀ i ∈ insert a s, Function.update n a k i ≤ d := by
      intro i hi
      rcases Finset.mem_insert.mp hi with he | hs
      · simpa [he] using hk
      · simpa [Function.update_of_ne (show i ≠ a from fun hia => ha (hia ▸ hs))] using hn i hs
    have hs : (∑ i ∈ s, Function.update n a k i • b i) = ∑ i ∈ s, n i • b i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (show i ≠ a from fun hia => ha (hia ▸ hi))]
    have hx := h _ hu
    rw [Finset.sum_insert ha, Function.update_self, hs, ← add_assoc] at hx
    exact hx

variable [Fintype ι]

def testDirection (b : Module.Basis ι ℤ R) (v : ι → ℕ) : R := ∑ i, v i • b i

theorem grid_zero (hf : Integral d f) (b : Module.Basis ι ℤ R)
    (h : ∀ v : ι → ℕ, (∀ i, v i ≤ d) → f (testDirection b v) = 0) : f = 0 := by
  funext x
  have hx := grid_extension hf b Finset.univ 0 (fun v hv => by
    rw [zero_add]
    exact h v (fun i => hv i (Finset.mem_univ i))) (b.repr x)
  rw [zero_add, b.sum_repr] at hx
  exact hx

end SarnakK.Forms
