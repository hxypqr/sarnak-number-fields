module

public import SarnakK.CornerLattice

/-!
# The right multiplication increment depends only on earlier coordinates
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Malcev
open Finset NumberField DifferenceLaw
open scoped Classical BigOperators

open PrimeTransfer
variable {p : Presentation} {M : Realization p}

open MvPolynomial

theorem earlier_weight {I : Type} {w : I → ℕ} (hp : ∀ i, 0 < w i)
    {m : I →₀ ℕ} {i j : I} (hi : i ∈ m.support) (hj : j ∈ m.support) (hij : i ≠ j) :
    w i < Finsupp.weight w m := by
  have hj' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hi' := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have h : m i * w i ≤ ∑ k ∈ m.support.erase j, m k * w k :=
    single_le_sum (f := fun k => m k * w k) (fun k _ => Nat.zero_le _) (mem_erase.mpr ⟨hij,hi⟩)
  simp only [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul]
  rw [← add_sum_erase _ _ hj]
  exact lt_of_le_of_lt ((Nat.le_mul_of_pos_left _ hi').trans h)
    (Nat.lt_add_of_pos_left (Nat.mul_pos hj' (hp j)))

theorem right_increment (h : IntegralModel M) (i : Fin p.dim)
    (x y t : M.G) (he : ∀ j, j < i → M.law.coord x j = M.law.coord y j) :
    M.law.coord (x*t) i - M.law.coord x i =
      M.law.coord (y*t) i - M.law.coord y i := by
  have aux (a) : M.law.coord a i =
      (M.law.mulPoly i).eval₂ (algebraMap ℚ ℝ) (Sum.elim (M.law.coord a) (M.law.coord 1)) :=
    by simpa only [mul_one] using M.law.mulLaw a 1 i
  rw [M.law.mulLaw x t i,M.law.mulLaw y t i,aux x,aux y]
  simp only [eval₂_eq,← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  by_cases hr : ∃ j, Sum.inr j ∈ a.support
  · obtain ⟨j,hj⟩ := hr
    have hprod (s : M.G) :
        (∏ k ∈ a.support, Sum.elim (M.law.coord x) (M.law.coord s) k ^ a k) =
        (∏ k ∈ a.support, Sum.elim (M.law.coord y) (M.law.coord s) k ^ a k) := by
      apply prod_congr rfl
      rintro (u|u) hu
      · have hl := earlier_weight (w := Sum.elim M.law.weight M.law.weight)
          (fun v => by cases v <;> exact M.law.positive _) hu hj (by simp)
        have hlt : M.law.weight u < M.law.weight i :=
          hl.trans_le ((le_weightedTotalDegree _ ha).trans (M.law.mulDegree i))
        have h₁ : u < i := lt_of_not_ge (fun hge => hlt.not_ge (h.sorted hge))
        simp only [Sum.elim_inl,he u h₁]
      · rfl
    rw [hprod,hprod]
  · have hprod (s : M.G) :
        (∏ k ∈ a.support, Sum.elim (M.law.coord s) (M.law.coord t) k ^ a k) =
        (∏ k ∈ a.support, Sum.elim (M.law.coord s) (M.law.coord 1) k ^ a k) := by
      apply prod_congr rfl
      rintro (u|u) hu
      · rfl
      exact (hr ⟨u,hu⟩).elim
    rw [hprod,hprod,sub_self,sub_self]

end SarnakK.Malcev
