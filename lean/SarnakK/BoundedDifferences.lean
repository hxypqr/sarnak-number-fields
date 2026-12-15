module

public import SarnakK.Products
public import SarnakK.Resample
public import SarnakK.FiniteMax
public import SarnakK.RecordExtension

/-!
# Bounded differences for records chosen after the residues

Coordinate alphabets can have different sizes. A coordinate is resampled
by an independent uniform draw. The logarithmic estimate does not require
independent scores, only independent coordinates of the underlying sample.
-/

@[expose] public section
namespace SarnakK
open scoped BigOperators Classical

variable {I : Type} [Fintype I] [DecidableEq I]
variable {Z : I → Type} [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)]

private lemma mean_diff {X : Type} [Fintype X] [Nonempty X] (f g : X → ℝ)
    {c : ℝ} (h : ∀ x, |f x - g x| ≤ c) :
    |(𝔼 x, f x) - 𝔼 x, g x| ≤ c := by
  rw [← Finset.expect_sub_distrib, abs_le]
  constructor
  · exact (Fintype.expect_const (ι := X) (-c)).symm.le.trans
      (Finset.expect_le_expect fun x _ => (abs_le.mp (h x)).1)
  · exact (Finset.expect_le_expect (fun x _ => (abs_le.mp (h x)).2)).trans_eq
      (Fintype.expect_const c)

/-- The resampling induction. The function already includes the Laplace parameter. -/
theorem resampling_mgf (s : Finset I) (f : (∀ i, Z i) → ℝ)
    (hs : ∀ z y, (∀ i ∈ s, z i = y i) → f z = f y)
    {c : ℝ} (_hc : 0 ≤ c) (hsmall : c ≤ 1/2)
    (hl : ∀ i ∈ s, ∀ z y, (∀ j, j ≠ i → z j = y j) → |f z - f y| ≤ c) :
    (𝔼 z, Real.exp (f z)) ≤ Real.exp ((𝔼 z, f z) + s.card * c^2) := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    let z : ∀ i, Z i := fun i => Classical.choice (inferInstance : Nonempty (Z i))
    have he : f = fun _ => f z := funext (fun y => hs y z (by simp))
    rw [he, Fintype.expect_const, Fintype.expect_const]
    simp
  | @insert i s hi ih =>
    let g (z : ∀ j, Z j) := 𝔼 x : Z i, f (Function.update z i x)
    have hg : ∀ z y, (∀ j ∈ s, z j = y j) → g z = g y := by
      intro z y hy
      refine Finset.expect_congr rfl fun x _ => hs _ _ ?_
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp
      · have hji : j ≠ i := by rintro rfl; contradiction
        simp only [Function.update_of_ne hji, hy j hj]
    have hg' : ∀ j ∈ s, ∀ z y, (∀ k, k ≠ j → z k = y k) → |g z - g y| ≤ c := by
      intro j hj z y hzy
      refine mean_diff _ _ (fun x => hl j (Finset.mem_insert_of_mem hj) _ _ ?_)
      intro k hk
      by_cases hki : k = i
      · subst k; simp
      · simp only [Function.update_of_ne hki, hzy k hk]
    have hlocal (z : ∀ j, Z j) :
        (𝔼 x : Z i, Real.exp (f (Function.update z i x))) ≤
          Real.exp (g z) * Real.exp (c^2) := by
      let u (x : Z i) := f (Function.update z i x)
      have hdev (x : Z i) : |u x - g z| ≤ c := by
        have hu := mean_diff (fun _ : Z i => u x) u (c := c) (fun y =>
          hl i (Finset.mem_insert_self _ _) (Function.update z i x) (Function.update z i y)
            (fun j hji => by simp only [Function.update_of_ne hji]))
        rw [Fintype.expect_const] at hu
        exact hu
      have hpoint (x : Z i) :
          Real.exp (u x) ≤ Real.exp (g z + c^2) * (1 + (u x - g z)) := by
        have hh := hdev x
        have hsq := sq_le_sq' (abs_le.mp hh).1 (abs_le.mp hh).2
        refine le_trans ?_ (mul_le_mul_of_nonneg_left
          (product_log_bound (hh.trans hsmall)) (Real.exp_pos _).le)
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith only [hsq]
      refine (Finset.expect_le_expect (fun x _ => hpoint x)).trans_eq ?_
      rw [← Finset.mul_expect, Finset.expect_add_distrib, Fintype.expect_const,
        Finset.expect_sub_distrib, Fintype.expect_const, show (𝔼 x, u x) = g z from rfl,
        sub_self, add_zero, mul_one, Real.exp_add]
    rw [← expect_resample (fun z => Real.exp (f z)) i]
    refine (Finset.expect_le_expect (fun z _ => hlocal z)).trans ?_
    rw [← Finset.expect_mul]
    refine (mul_le_mul_of_nonneg_right (ih g hg hg') (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, show (𝔼 z, g z) = 𝔼 z, f z from expect_resample f i,
      Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    congr 1
    ring

/-- Simultaneous control for an arbitrary choice of record. Here c is
the change of the complete statistic on changing one coordinate. -/
theorem adaptive_bounded_differences {J : Type} [Fintype J] [Nonempty J]
    (f : J → (∀ i, Z i) → ℝ) (pick : (∀ i, Z i) → J)
    {c t : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (hsmall : t*c ≤ 1/2)
    (hl : ∀ a i, ∀ z y, (∀ j, j ≠ i → z j = y j) → |f a z - f a y| ≤ c) :
    (𝔼 z, |f (pick z) z - (𝔼 y, f (pick z) y)|) ≤
      (Real.log (2 * Fintype.card J) + Fintype.card I * (t*c)^2) / t := by
  let d (a : J) (z : ∀ i, Z i) := f a z - 𝔼 y, f a y
  have hboth (a : J) (v : ℝ) (hv : |v| = t) :
      (𝔼 z, Real.exp (v * d a z)) ≤ Real.exp (Fintype.card I * (t*c)^2) := by
    have hmean : (𝔼 z, v * d a z) = 0 := by
      unfold d
      rw [← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const,
        sub_self, mul_zero]
    have h := resampling_mgf Finset.univ (fun z => v * d a z)
      (fun z y hzy => by rw [show z = y from funext (fun i => hzy i (Finset.mem_univ i))])
      (mul_nonneg ht.le hc) hsmall (fun i _ z y hzy => by
        unfold d
        rw [← mul_sub, sub_sub_sub_cancel_right, abs_mul, hv]
        exact mul_le_mul_of_nonneg_left (hl a i z y hzy) ht.le)
    rwa [hmean, zero_add, Finset.card_univ] at h
  exact finite_max_mgf d pick ht (fun a => hboth a t (abs_of_pos ht))
    (fun a => hboth a (-t) (by rw [abs_neg, abs_of_pos ht]))

open RecordExtension

/-- A common exceptional event incurs one probability penalty, regardless
of the number of possible records. The distance can be Hamming distance. -/
theorem adaptive_good_set {J : Type} [Fintype J] [Nonempty J]
    (G : Set (∀ i, Z i)) (d : (∀ i, Z i) → (∀ i, Z i) → ℝ)
    (f : J → (∀ i, Z i) → ℝ) (pick : (∀ i, Z i) → J)
    (hd : Distance d) (hone : ∀ i, ∀ z y, (∀ j, j ≠ i → z j = y j) → d z y ≤ 1)
    {c t A B : ℝ} (hc : 0 ≤ c) (ht : 0 < t) (hsmall : t*c ≤ 1/2) (hB : 0 ≤ B)
    (hf : ∀ a z, |f a z| ≤ A) (hb : ∀ a, ∀ z ∈ G, |f a z| ≤ B)
    (hl : ∀ a, ∀ z ∈ G, ∀ y ∈ G, |f a z - f a y| ≤ c * d z y) :
    (𝔼 z, |f (pick z) z - (𝔼 y, f (pick z) y)|) ≤
      (Real.log (2 * Fintype.card J) + Fintype.card I * (t*c)^2) / t +
      2 * (A + B) * badProb G := by
  obtain ⟨g, _, _, hg, _, h⟩ := uniform_extension G d c A B f hd hc hB hf hb hl
  refine (h pick).trans (add_le_add ?_ le_rfl)
  exact adaptive_bounded_differences g pick hc ht hsmall (fun a i z y hzy =>
    (hg a z y).trans (mul_le_of_le_one_right hc (hone i z y hzy)))

end SarnakK
