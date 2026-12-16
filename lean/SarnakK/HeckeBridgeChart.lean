module

public import SarnakK.HeckeBridgePolynomial

/-!
# Coordinate data used from a Mal'cev presentation

The chart records only the polynomial right shifts along the lattice
basis and the right displacement polynomial. In second-kind coordinates
a shift in direction i fixes earlier coordinates and adds its parameter
at i. The observable is invariant under the integral shifts and Lipschitz
for the displacement. No compact coefficient reduction is assumed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Malcev
open MvPolynomial
open scoped Classical

abbrev Space (r : ℕ) := Fin r → ℝ

variable {r : ℕ}

def withParameter (x : Space r) (t : ℝ) : Option (Fin r) → ℝ
  | none => t
  | some i => x i

structure Chart (r : ℕ) where
  right : Fin r → Fin r → MvPolynomial (Option (Fin r)) ℝ
  earlier : ∀ (i j : Fin r), j < i → ∀ x t,
    coords (right i) (withParameter x t) j = x j
  diagonal : ∀ (i : Fin r) x t, coords (right i) (withParameter x t) i = x i + t
  difference : Fin r → MvPolynomial (Fin r ⊕ Fin r) ℝ
  self : ∀ x : Space r, coords difference (Sum.elim x x) = 0

namespace Chart

variable (A : Chart r)

def shift (i : Fin r) (x : Space r) (t : ℝ) : Space r :=
  coords (A.right i) (withParameter x t)

def displacement (x y : Space r) : Space r :=
  coords A.difference (Sum.elim x y)

structure Observable (L : ℝ) (F : Space r → ℂ) : Prop where
  unit : ∀ x, ‖F x‖ ≤ 1
  period : ∀ (i : Fin r) (x : Space r) (m : ℤ), F (A.shift i x m) = F x
  lip : ∀ x y, ‖F x-F y‖ ≤ L*‖A.displacement x y‖

theorem reduce (x : Space r) :
    ∃ y : Space r, ‖y‖ ≤ 1 ∧ ∀ {L F}, A.Observable L F → F y = F x := by
  have h : ∀ n : ℕ, n ≤ r → ∃ y : Space r,
      (∀ i : Fin r, i.val < n → 0 ≤ y i ∧ y i < 1) ∧
      ∀ {L F}, A.Observable L F → F y = F x := by
    intro n hn
    induction n with
    | zero => exact ⟨x,fun _ hi => (Nat.not_lt_zero _ hi).elim,fun _ => rfl⟩
    | succ n ih =>
      obtain ⟨y,hy,he⟩ := ih (Nat.le_of_succ_le hn)
      let i : Fin r := ⟨n,hn⟩
      let m := -⌊y i⌋
      refine ⟨A.shift i y m,?_,fun hF => (hF.period i y m).trans (he hF)⟩
      intro j hj
      unfold shift
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|heq
      · rw [A.earlier i j hlt]
        exact hy j hlt
      have hji : j = i := Fin.ext heq
      rw [hji,A.diagonal]
      unfold m
      rw [Int.cast_neg,← sub_eq_add_neg]
      exact ⟨sub_nonneg.mpr (Int.floor_le _),sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)⟩
  obtain ⟨y,hy,he⟩ := h r le_rfl
  refine ⟨y,(pi_norm_le_iff_of_nonneg zero_le_one).mpr ?_,he⟩
  intro i
  obtain ⟨h₁,h₂⟩ := hy i i.isLt
  rw [Real.norm_eq_abs,abs_of_nonneg h₁]
  exact h₂.le

theorem displacement_modulus :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ {R : ℝ}, 1 ≤ R →
    ∀ x y : Space r, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖A.displacement x y‖ ≤ C*R^d*‖x-y‖ := by
  obtain ⟨C,hC,d,hd⟩ := coords_modulus A.difference
  refine ⟨C,hC,d,?_⟩
  intro R hR x y hx hy
  have h₀ := zero_le_one.trans hR
  have hxy : ‖Sum.elim x y‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg h₀).mpr
    rintro (i|j)
    · exact (norm_le_pi_norm x i).trans hx
    exact (norm_le_pi_norm y j).trans hy
  have hyy : ‖Sum.elim y y‖ ≤ R := by
    apply (pi_norm_le_iff_of_nonneg h₀).mpr
    rintro (i|j)
    · exact (norm_le_pi_norm y i).trans hy
    exact (norm_le_pi_norm y j).trans hy
  have he : ‖Sum.elim x y-Sum.elim y y‖ ≤ ‖x-y‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    rintro (i|j)
    · exact norm_le_pi_norm (x-y) i
    simp
  have hh := hd hR _ _ hxy hyy
  rw [A.self,sub_zero] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left he (by positivity))

theorem observable_modulus {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ d : ℕ, ∀ {F}, A.Observable L F → ∀ {R : ℝ}, 1 ≤ R →
    ∀ x y : Space r, ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖F x-F y‖ ≤ C*R^d*‖x-y‖ := by
  obtain ⟨C,hC,d,hd⟩ := A.displacement_modulus
  refine ⟨L*C,by positivity,d,?_⟩
  intro F hF R hR x y hx hy
  exact (hF.lip x y).trans ((mul_le_mul_of_nonneg_left (hd hR x y hx hy) hL).trans_eq
    (by ring))

end Chart
end SarnakK.Malcev
