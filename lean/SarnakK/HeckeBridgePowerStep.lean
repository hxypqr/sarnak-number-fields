module

public import SarnakK.HeckeBridgePowerGrid

/-!
# A weighted polynomial increment loses one degree
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace PowerGrid
open Malcev Polynomial
variable {d j k l s : ℕ} {f g : ℕ → ℝ}

variable {I : Type} {w : I → ℕ}
open MvPolynomial

theorem reduce_weight (hw : ∀ i, 0 < w i) {a : (I ⊕ I) →₀ ℕ} {i : I}
    (hi : Sum.inr i ∈ a.support) (ha : Finsupp.weight (Sum.elim w w) a ≤ d+1) :
    ∑ l ∈ a.support, a l * Sum.elim w (fun _ => 0) l ≤ d := by
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul] at ha
  apply Nat.le_of_lt_succ
  refine lt_of_lt_of_le ?_ ha
  refine Finset.sum_lt_sum ?_ ⟨_,hi,?_⟩
  · rintro (j|j) _
    · exact le_rfl
    simp
  simpa only [Sum.elim_inr,mul_zero] using
    Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)) (hw i)

theorem product_step {a : (I ⊕ I) →₀ ℕ}
    (ha : ∑ l ∈ a.support, a l * Sum.elim w (fun _ => 0) l ≤ d)
    {x : ℕ → I → ℝ} (hx : ∀ i, w i ≤ d → HasDegree (w i) (fun n => x n i))
    (z : I → ℝ) : HasDegree d
      (fun n => ∏ l ∈ a.support, Sum.elim (x n) z l ^ a l) := by
  refine HasDegree.mono (HasDegree.products a.support (w := fun l => a l * Sum.elim w (fun _ => 0) l)
    (x := fun l n => Sum.elim (x n) z l ^ a l) ?_) ha
  rintro (i|i) hi
  · have h : w i ≤ d := by
      have h' := Finset.single_le_sum
        (f := fun l => a l * Sum.elim w (fun _ => 0) l) (fun _ _ => Nat.zero_le _) hi
      exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))).trans
        (h'.trans ha)
    exact (hx i h).power _
  exact HasDegree.constant (z i ^ a (Sum.inr i)) _

theorem increment (hw : ∀ i, 0 < w i) {p : MvPolynomial (I ⊕ I) ℚ}
    (hp : weightedTotalDegree (Sum.elim w w) p ≤ d+1)
    {x : ℕ → I → ℝ} (hx : ∀ i, w i ≤ d → HasDegree (w i) (fun n => x n i))
    (z : I → ℝ) : HasDegree d (fun n =>
      p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (x n) z) -
      p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (x n) 0)) := by
  simp only [MvPolynomial.eval₂_eq,← Finset.sum_sub_distrib]
  apply HasDegree.sums
  intro a ha
  by_cases h : ∃ i, Sum.inr i ∈ a.support
  · obtain ⟨i,hi⟩ := h
    have hd := reduce_weight hw hi ((le_weightedTotalDegree _ ha).trans hp)
    exact ((product_step hd hx z).scale _).sub ((product_step hd hx 0).scale _)
  have he (n) : (∏ l ∈ a.support, Sum.elim (x n) z l ^ a l) =
      ∏ l ∈ a.support, Sum.elim (x n) 0 l ^ a l := by
    refine Finset.prod_congr rfl ?_
    rintro (i|i) hi
    · rfl
    exact (h ⟨i,hi⟩).elim
  simp only [he,sub_self]
  exact HasDegree.constant _ _

variable {G : Type} [Group G] {X : G → I → ℝ}

theorem polynomial_powers (hw : ∀ i, 0 < w i) (h₀ : X 1 = 0)
    (h : ∀ i, ∃ p : MvPolynomial (I ⊕ I) ℚ,
      weightedTotalDegree (Sum.elim w w) p ≤ w i ∧
      ∀ x y, X (x*y) i = p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (X x) (X y)))
    (x : G) (i : I) : HasDegree (w i) (fun n => X (x^n) i) := by
  suffices ∀ d i, w i ≤ d → HasDegree (w i) (fun n => X (x^n) i) from this _ i le_rfl
  intro d
  induction d with
  | zero => exact fun i hi => ((hw i).not_ge hi).elim
  | succ d ih =>
    intro i hi
    rcases hi.eq_or_lt with he|hl
    · obtain ⟨p,hp,hp'⟩ := h i
      have hx := increment hw (hp.trans he.le) (x := fun n => X (x^n)) ih (X x)
      have h₁ (n : ℕ) :
          p.eval₂ (algebraMap ℚ ℝ) (Sum.elim (X (x^n)) 0) = X (x^n) i := by
        rw [← h₀,← hp',mul_one]
      rw [he]
      apply HasDegree.step
      simpa only [← hp',h₁,pow_succ] using hx
    exact ih _ (Nat.le_of_lt_succ hl)

end PowerGrid
end Lifting
end SarnakK.PrimeTransfer.MarkWave
