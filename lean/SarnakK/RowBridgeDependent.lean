module

public import SarnakK.RowBridgeBernstein

/-!
# Signed Bernstein bounds with a different alphabet at every site
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {X I J : Type} [Fintype X] [Nonempty X]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] {b t : ℝ}

theorem signed_mgf (f : X → ℝ) {m : ℝ}
    (hb : ∀ z, |f z| ≤ b) (hm : (𝔼 z, |f z|) ≤ m) (ht : |t| * b ≤ 1/2) :
    (𝔼 z, Real.exp (t * (f z - 𝔼 x, f x))) ≤ Real.exp (2*t^2*b*m) := by
  let a := 𝔼 x, f x
  have hb₀ : 0 ≤ b := (abs_nonneg (f (Classical.arbitrary X))).trans (hb _)
  have h (z : X) : Real.exp (t * f z) ≤ 1 + t * f z + (2*t^2*b)*|f z| := by
    have hs : t * f z ≤ 1/2 := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb z) (abs_nonneg t)).trans ht
    refine (exp_upper_quadratic hs).trans ?_
    rw [mul_pow,add_le_add_iff_left,← mul_assoc]
    have he : (f z)^2 ≤ b * |f z| := by
      rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right (hb z) (abs_nonneg _)
    exact (mul_le_mul_of_nonneg_left he
      (by positivity : 0 ≤ 2*t^2)).trans_eq (by ring)
  have he : (𝔼 z, Real.exp (t * f z)) ≤ Real.exp (t*a + 2*t^2*b*m) := by
    refine (Finset.expect_le_expect (fun z _ => h z)).trans ?_
    rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const,
      ← Finset.mul_expect,← Finset.mul_expect]
    change 1 + t*a + 2*t^2*b*(𝔼 z, |f z|) ≤ _
    refine le_trans ?_ (Real.add_one_le_exp _)
    linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*t^2*b)]
  simp only [mul_sub]
  simp only [sub_eq_add_neg,Real.exp_add,← Finset.expect_mul]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  apply congrArg Real.exp
  unfold a
  ring

def separateSum (g : ∀ i, Z i → ℝ) (z : ∀ i, Z i) : ℝ :=
  ∑ i, (g i (z i) - 𝔼 x, g i x)

theorem separateSum_mgf (g : ∀ i, Z i → ℝ) (m : I → ℝ)
    (hb : ∀ i x, |g i x| ≤ b)
    (hm : ∀ i, (𝔼 x, |g i x|) ≤ m i) (ht : |t| * b ≤ 1/2) :
    (𝔼 z, Real.exp (t * separateSum g z)) ≤ Real.exp (2*t^2*b*∑ i, m i) := by
  let f (i : I) (x : Z i) := Real.exp (t * (g i x - 𝔼 a, g i a))
  simp only [separateSum,Finset.mul_sum,Real.exp_sum]
  rw [expect_prod_coords f]
  exact Finset.prod_le_prod₀ (fun i _ => Finset.expect_nonneg fun x _ => (Real.exp_pos _).le)
    (fun i _ => signed_mgf (g i) (hb i) (hm i) ht)

theorem separateSum_max (g : J → ∀ i, Z i → ℝ) (m : I → ℝ)
    (hb : ∀ j i x, |g j i x| ≤ b)
    (hm : ∀ j i, (𝔼 x, |g j i x|) ≤ m i) (ht : 0 < t) (hs : t * b ≤ 1/2)
    (pick : (∀ i, Z i) → J) :
    (𝔼 z, |separateSum (g (pick z)) z|) ≤
      (Real.log (2 * Fintype.card J) + 2*t^2*b*∑ i, m i) / t := by
  refine finite_max_mgf (fun j => separateSum (g j)) pick ht ?_ ?_
  · exact fun j => separateSum_mgf _ m (hb j) (hm j) (by rwa [abs_of_pos ht])
  · intro j
    simpa only [neg_sq] using separateSum_mgf (g j) m (hb j) (hm j)
      (t := -t) (by rwa [abs_neg,abs_of_pos ht])

end SarnakK.RecordFit
