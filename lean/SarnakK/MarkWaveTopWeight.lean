module

public import SarnakK.MarkWaveGroup

/-!
# The axes of largest weight commute with the whole group

A monomial containing a variable of maximal weight cannot contain
another variable. On disjoint inputs, one of which is concentrated
on those axes, the polynomial therefore splits exactly.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open MvPolynomial
open scoped Classical BigOperators

variable {I : Type} {w : I → ℕ} {n : ℕ}

theorem support_single {a : I →₀ ℕ} (hw : ∀ i, 0 < w i)
    (ha : Finsupp.weight w a ≤ n) {i : I} (hi : i ∈ a.support) (hn : n ≤ w i) :
    ∀ j ∈ a.support, j = i := by
  intro j hj
  by_contra h
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul] at ha
  rw [← Finset.sum_erase_add _ _ hi] at ha
  have hi' : n ≤ a i * w i := hn.trans (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp hi)))
  have hj' : 0 < a j * w j :=
    Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)) (hw j)
  have h₁ : a j * w j ≤ ∑ l ∈ a.support.erase i, a l * w l :=
    Finset.single_le_sum (f := fun l => a l * w l) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨h,hj⟩)
  omega

theorem eval_split {p : MvPolynomial I ℚ} (hw : ∀ i, 0 < w i)
    (hp : weightedTotalDegree w p ≤ n) {x y : I → ℝ}
    (hy : ∀ i, y i ≠ 0 → n ≤ w i ∧ x i = 0) :
    p.eval₂ (algebraMap ℚ ℝ) (x+y) + p.eval₂ (algebraMap ℚ ℝ) 0 =
      p.eval₂ (algebraMap ℚ ℝ) x + p.eval₂ (algebraMap ℚ ℝ) y := by
  simp only [eval₂_eq,Pi.zero_apply,← Finset.sum_add_distrib,← mul_add]
  refine Finset.sum_congr rfl fun a ha => ?_
  by_cases h : ∀ i ∈ a.support, y i = 0
  · have h₁ := Finset.prod_congr (s₁ := a.support) (s₂ := a.support) rfl
      (f := fun i => (x+y) i ^ a i) (g := fun i => x i ^ a i)
      (fun i hi => by simp [h i hi])
    have h₂ := Finset.prod_congr (s₁ := a.support) (s₂ := a.support) rfl
      (f := fun i => y i ^ a i) (g := fun i => (0:ℝ)^a i) (fun i hi => by rw [h i hi])
    rw [h₁,h₂]
  push Not at h
  obtain ⟨i,hi,h₀⟩ := h
  obtain ⟨hn,hx⟩ := hy i h₀
  have he := support_single hw ((le_weightedTotalDegree w ha).trans hp) hi hn
  have h₁ := Finset.prod_congr (s₁ := a.support) (s₂ := a.support) rfl
    (f := fun j => (x+y) j ^ a j) (g := fun j => y j ^ a j)
    (fun j hj => by simp [he j hj,hx])
  have h₂ := Finset.prod_congr (s₁ := a.support) (s₂ := a.support) rfl
    (f := fun j => x j ^ a j) (g := fun j => (0:ℝ)^a j)
    (fun j hj => by rw [he j hj,hx])
  rw [h₁,h₂,add_comm]

end SarnakK.Malcev
