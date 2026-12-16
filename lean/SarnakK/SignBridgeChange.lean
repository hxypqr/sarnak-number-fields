module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Two finite changes of variables for the longer scale

The ambient finite sets may be larger than the supports. This lets all
prime labels and all shifts use one common annulus.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open scoped BigOperators Classical

variable {G : Type}

theorem sign_sum_reindex (U D : Finset G) (g : G → G) (hg : Function.Injective g)
    (F : G → ℝ) (hU : ∀ x ∉ U, F x = 0)
    (hD : ∀ x, F x ≠ 0 → ∃ y ∈ D, g y = x) :
    ∑ x ∈ U, F x = ∑ y ∈ D, F (g y) := by
  calc
    _ = ∑ x ∈ U ∩ D.image g, F x := by
      symm
      refine Finset.sum_subset Finset.inter_subset_left fun x hx h => ?_
      by_contra hn
      exact h (Finset.mem_inter.mpr ⟨hx, Finset.mem_image.mpr (hD x hn)⟩)
    _ = ∑ x ∈ D.image g, F x := by
      refine Finset.sum_subset Finset.inter_subset_right fun x hx h => ?_
      exact hU x (fun hu => h (Finset.mem_inter.mpr ⟨hu,hx⟩))
    _ = _ := Finset.sum_image hg.injOn

theorem sign_sum_shift [AddCommGroup G] (U D C : Finset G) (hC : C.Nonempty)
    (F : G → ℝ) (hU : ∀ x ∉ U, F x = 0)
    (hD : ∀ x, F x ≠ 0 → ∀ i ∈ C, x - i ∈ D) :
    ∑ x ∈ U, F x = ∑ y ∈ D, 𝔼 i ∈ C, F (y+i) := by
  rw [← Finset.expect_sum_comm]
  symm
  refine (Finset.expect_congr rfl ?_).trans (Finset.expect_const hC _)
  intro i hi
  exact (sign_sum_reindex U D (fun y => y+i) (fun _ _ h => add_right_cancel h) F hU
    (fun x hx => ⟨x-i, hD x hx i hi, sub_add_cancel x i⟩)).symm

section Prime
variable [CommRing G] [IsDomain G]

theorem sign_sum_pull (T U D : Finset G) (v f A : G → ℝ)
    (hT : ∀ p ∈ T, p ≠ 0 ∧ ∀ x, f (p*x) = -f x)
    (hU : ∀ n ∉ U, A n = 0) (hD : ∀ p ∈ T, ∀ x, A (p*x) ≠ 0 → x ∈ D) :
    (∑ n ∈ U, (𝔼 p : ↥T, v p.val * if p.val ∣ n then 1 else 0) * (f n * A n)) =
    𝔼 p : ↥T, -v p.val * (∑ x ∈ D, f x * A (p.val*x)) := by
  simp only [Finset.expect_mul]
  rw [← Finset.expect_sum_comm]
  refine Finset.expect_congr rfl fun p _ => ?_
  let F (n : G) := v p.val * (if p.val ∣ n then 1 else 0) * (f n * A n)
  obtain ⟨hp,hf⟩ := hT p.val p.property
  have hu : ∀ n ∉ U, F n = 0 := by
    intro n hn
    simp [F,hU n hn]
  have hd (n : G) (hn : F n ≠ 0) : ∃ x ∈ D, p.val*x = n := by
    by_cases h : p.val ∣ n
    · obtain ⟨x,rfl⟩ := h
      refine ⟨x,hD p.val p.property x ?_,rfl⟩
      intro ha
      exact hn (by simp [F,ha])
    · exact (hn (by simp [F,h])).elim
  rw [sign_sum_reindex U D (fun x => p.val*x) (fun _ _ h => mul_left_cancel₀ hp h)
    F hu hd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [F,ite_eq_left (dvd_mul_right p.val x),hf]
  ring

theorem sign_pull_bound (T U D : Finset G) [Nonempty ↥T] (v f A : G → ℝ)
    (hT : ∀ p ∈ T, p ≠ 0 ∧ ∀ x, f (p*x) = -f x)
    (hU : ∀ n ∉ U, A n = 0) (hD : ∀ p ∈ T, ∀ x, A (p*x) ≠ 0 → x ∈ D)
    {M B : ℝ} (hv : ∀ p ∈ T, |v p| ≤ M)
    (hb : ∀ p ∈ T, |∑ x ∈ D, f x * A (p*x)| ≤ B) :
    |∑ n ∈ U, (𝔼 p : ↥T, v p.val * if p.val ∣ n then 1 else 0) * (f n * A n)| ≤
      M * B := by
  rw [sign_sum_pull T U D v f A hT hU hD]
  refine (Finset.abs_expect_le _ _).trans ((Finset.expect_le_expect ?_).trans_eq
    (Fintype.expect_const _))
  intro p _
  rw [abs_mul,abs_neg]
  exact mul_le_mul (hv p.val p.property) (hb p.val p.property)
    (abs_nonneg _) ((abs_nonneg _).trans (hv p.val p.property))

end Prime
end SarnakK.OrdinaryLaw
