module

public import SarnakK.CornerRound
public import SarnakK.HeckeBridgeChart

/-!
# Integer-valued completion with a degree bound
-/

@[expose] public section
noncomputable section


namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

variable {n k l : ℕ} {f g : Bits n → ℝ}

theorem BitOrder.fill (hf : BitOrder k f) (hk : k ≤ n) {z : Bits n → ℤ} {ε : ℝ}
    (hε : 0 ≤ ε) (hs : (6:ℝ)^n * ε < 1)
    (hz : ∀ b, b ≠ bottomBit n → |(z b:ℝ) + f b| ≤ ε) :
    ∃ w : Bits n → ℤ, BitOrder k (fun b => (w b:ℝ)) ∧
      (∀ b, b ≠ bottomBit n → w b = z b) ∧
      |(w (bottomBit n):ℝ) + f (bottomBit n)| ≤ 3^n * ε := by
  have hm : BitOrder k (fun b => -f b) := by simpa using (BitOrder.zero n k).sub hf
  obtain ⟨v,hv⟩ := hm.predict hk hε (z := z) (by simpa [sub_neg_eq_add] using hz)
  let w (b : Bits n) := if b = bottomBit n then v else z b
  refine ⟨w,?_,fun b h => ite_eq_right h,by simpa [w] using hv⟩
  refine hm.rounding (ε := 3^n*ε) (by positivity) ?_ ?_
  · rw [← mul_assoc,← mul_pow]
    norm_num
    exact hs
  intro b
  by_cases hb : b = bottomBit n
  · subst b; simpa [w] using hv
  rw [show w b = z b from ite_eq_right hb,sub_neg_eq_add]
  exact (hz b hb).trans (le_mul_of_one_le_left hε (one_le_pow₀ (by norm_num)))

open MvPolynomial

set_option maxHeartbeats 500000 in
theorem bitOrder_eval {I : Type} (p : MvPolynomial I ℝ) (k : ℕ) :
    ∃ l : ℕ, ∀ {n : ℕ} (x : Bits n → I → ℝ), (∀ i, BitOrder k (fun b => x b i)) →
      BitOrder l (fun b => eval (x b) p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨1,?_⟩
    intro n x _
    simp only [eval_C]
    exact BitOrder.const n c
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨c,hc⟩ := hq
    refine ⟨max a c,?_⟩
    intro n x hx
    simp only [MvPolynomial.eval_add]
    exact ((ha x hx).raise (le_max_left _ _)).add ((hc x hx).raise (le_max_right _ _))
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    refine ⟨a+k,?_⟩
    intro n x hx
    simp only [MvPolynomial.eval_mul,eval_X]
    exact (ha x hx).mul (hx i)

end SarnakK.Malcev
