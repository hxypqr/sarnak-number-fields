module

public import SarnakK.HeckeBridgeRate

/-!
# Sampling a finite list of records from the block starts

The same residue can occur at many starts. The record can vary between
all of them, because one maximizing record is selected separately at
each value of the residue. Only an upper bound on each fibre is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {Ω X Y V J : Type} [Fintype Ω] [Fintype X] [Fintype Y] [Fintype V]
    [Fintype J] [Nonempty J]

theorem product_expect (f : X × Y → ℝ) :
    (𝔼 p, f p) = 𝔼 x, 𝔼 y, f (x,y) := by
  simp only [Fintype.expect_eq_sum_div_card,Fintype.sum_prod_type,Fintype.card_prod,
    Nat.cast_mul,div_eq_mul_inv,← Finset.sum_mul,mul_inv_rev]
  ring

structure BlockSample (w : Ω → ℝ) (z : Ω → X) (C : ℝ) : Prop where
  pos : 0 ≤ C
  nonneg : ∀ x, 0 ≤ w x
  density : ∀ t, (∑ x, if z x = t then w x else 0) ≤ C / Fintype.card X

theorem BlockSample.bound {w : Ω → ℝ} {z : Ω → X} {C : ℝ}
    (h : BlockSample w z C) (f : X → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (∑ x, w x * f (z x)) ≤ C * 𝔼 t, f t := by
  calc
    _ = ∑ t, (∑ x, if z x = t then w x else 0) * f t := by
      simp only [Finset.sum_mul,ite_mul,zero_mul]
      rw [Finset.sum_comm]
      simp
    _ ≤ ∑ t, C / Fintype.card X * f t :=
      Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_right (h.density t) (hf t)
    _ = _ := by
      rw [← Finset.mul_sum,Fintype.expect_eq_sum_div_card]
      ring

def fluctuation (m : V → ℝ) (f : V → ℂ) : ℂ :=
  ∑ v, ((m v - 1 : ℝ) : ℂ) * f v

def weightedMesh (w : Ω → ℝ) (f : J → V → ℂ) (F : Ω → V → ℂ) (η : ℝ) : Prop :=
  ∀ x, ∃ j, ∀ v, ‖F x v - (w x : ℂ) * f j v‖ ≤ w x * η

theorem fluctuation_close (m : V → ℝ) (hm : ∀ v, 0 ≤ m v)
    (F f : V → ℂ) {w η : ℝ} (hw : 0 ≤ w)
    (h : ∀ v, ‖F v - (w : ℂ) * f v‖ ≤ w * η) :
    ‖fluctuation m F‖ ≤ w * (‖fluctuation m f‖ + η * (∑ v, (m v + 1))) := by
  have he : fluctuation m F = w * fluctuation m f +
      ∑ v, ((m v - 1 : ℝ) : ℂ) * (F v - (w : ℂ) * f v) := by
    unfold fluctuation
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [he,mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hw]
  · rw [Finset.mul_sum,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hh : |m v - 1| ≤ m v + 1 := by
      simpa only [abs_of_nonneg (hm v),abs_one] using abs_sub (m v) 1
    exact (mul_le_mul hh (h v) (norm_nonneg _) (by linarith only [hm v])).trans_eq (by ring)

variable [Nonempty X]

theorem sampled_max {w : Ω → ℝ} {z : Ω → X} {C η ε : ℝ}
    (h : BlockSample w z C) (m : X → V → ℝ) (hm : ∀ x v, 0 ≤ m x v)
    (hme : ∀ v, (𝔼 x, m x v) = 1)
    (f : J → V → ℂ) (F : Ω → V → ℂ) (hη : 0 ≤ η) (hmesh : weightedMesh w f F η)
    (hmax : ∀ pick : X → J,
      (𝔼 x, ‖fluctuation (m x) (f (pick x))‖) ≤ ε * Fintype.card V) :
    ‖∑ x, fluctuation (m (z x)) (F x)‖ ≤ C * ((ε + 2*η) * Fintype.card V) := by
  have hp (x : X) : ∃ j, ∀ i, ‖fluctuation (m x) (f i)‖ ≤ ‖fluctuation (m x) (f j)‖ := by
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ
      (fun i => ‖fluctuation (m x) (f i)‖) Finset.univ_nonempty
    exact ⟨j,fun i => hj i (Finset.mem_univ _)⟩
  choose pick hpick using hp
  let g (x : X) := ‖fluctuation (m x) (f (pick x))‖ + η * ∑ v, (m x v + 1)
  have hg (x : X) : 0 ≤ g x := add_nonneg (norm_nonneg _)
    (mul_nonneg hη (Finset.sum_nonneg fun v _ => add_nonneg (hm x v) zero_le_one))
  refine (norm_sum_le _ _).trans (le_trans ?_ ((h.bound g hg).trans ?_))
  · refine Finset.sum_le_sum fun x _ => ?_
    obtain ⟨j,hj⟩ := hmesh x
    refine (fluctuation_close _ (hm (z x)) _ _ (h.nonneg x) hj).trans ?_
    exact mul_le_mul_of_nonneg_left (add_le_add (hpick (z x) j) le_rfl) (h.nonneg x)
  · refine mul_le_mul_of_nonneg_left ?_ h.pos
    unfold g
    simp only [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_sum_comm,hme,
      Fintype.expect_const,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    linarith only [hmax pick]

end SarnakK.RecordFit
