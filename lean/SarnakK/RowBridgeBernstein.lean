module

public import SarnakK.FiniteMax
public import SarnakK.ProductAverage

/-!
# A variance-sensitive estimate for independent nonnegative row entries
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {X V J : Type} [Fintype X] [Nonempty X] [Fintype V]
    [Fintype J] [Nonempty J] {b t : ℝ}

theorem exp_upper_quadratic {u : ℝ} (hu : u ≤ 1/2) :
    Real.exp u ≤ 1 + u + 2 * u^2 := by
  have hn : 0 ≤ 1 + u + 2 * u^2 := by nlinarith only [sq_nonneg (u + 1/4)]
  have h := Real.add_one_le_exp (-u)
  rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos u)] at h
  have hx : 1 ≤ (1 + u + 2*u^2) * (-u + 1) := by
    nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu)]
  calc
    _ ≤ ((1 + u + 2*u^2) * (-u + 1)) * Real.exp u :=
      le_mul_of_one_le_left (Real.exp_pos _).le hx
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right hn h

theorem single_mgf (f : X → ℝ) {m : ℝ} (h₀ : ∀ z, 0 ≤ f z)
    (hb : ∀ z, f z ≤ b) (hm : (𝔼 z, f z) ≤ m) (ht : |t| * b ≤ 1/2) :
    (𝔼 z, Real.exp (t * (f z - 𝔼 x, f x))) ≤ Real.exp (2*t^2*b*m) := by
  let a := 𝔼 x, f x
  have hb₀ : 0 ≤ b := (h₀ (Classical.arbitrary X)).trans (hb _)
  have h (z : X) : Real.exp (t * f z) ≤ 1 + t * f z + (2*t^2*b)*f z := by
    have hs := (mul_le_mul_of_nonneg_right (le_abs_self t) (h₀ z)).trans
      ((mul_le_mul_of_nonneg_left (hb z) (abs_nonneg t)).trans ht)
    refine (exp_upper_quadratic hs).trans ?_
    rw [mul_pow,add_le_add_iff_left,← mul_assoc]
    exact (mul_le_mul_of_nonneg_left
      (show (f z)^2 ≤ b*f z by rw [sq]; exact mul_le_mul_of_nonneg_right (hb z) (h₀ z))
      (by positivity : 0 ≤ 2*t^2)).trans_eq (by ring)
  have he : (𝔼 z, Real.exp (t * f z)) ≤ Real.exp (t*a + 2*t^2*b*m) := by
    refine (Finset.expect_le_expect (fun z _ => h z)).trans ?_
    rw [Finset.expect_add_distrib,Finset.expect_add_distrib,Fintype.expect_const,
      ← Finset.mul_expect,← Finset.mul_expect]
    refine le_trans ?_ (Real.add_one_le_exp _)
    change 1 + t*a + 2*t^2*b*a ≤ _
    linarith only [mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*t^2*b)]
  simp only [mul_sub]
  simp only [sub_eq_add_neg,Real.exp_add,← Finset.expect_mul]
  refine (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  apply congrArg Real.exp
  unfold a
  ring

def centredSum (g : V → X → ℝ) (z : V → X) : ℝ :=
  ∑ v, (g v (z v) - 𝔼 a, g v a)

theorem centredSum_mgf (g : V → X → ℝ) (m : V → ℝ)
    (h₀ : ∀ v z, 0 ≤ g v z) (hb : ∀ v z, g v z ≤ b)
    (hm : ∀ v, (𝔼 z, g v z) ≤ m v) (ht : |t| * b ≤ 1/2) :
    (𝔼 z, Real.exp (t * centredSum g z)) ≤ Real.exp (2*t^2*b*∑ v, m v) := by
  let f (v : V) (x : X) := Real.exp (t * (g v x - 𝔼 y, g v y))
  simp only [centredSum,Finset.mul_sum,Real.exp_sum]
  rw [expect_prod_coords (Z := fun _ : V => X) f]
  exact Finset.prod_le_prod₀ (fun v _ => Finset.expect_nonneg fun x _ => (Real.exp_pos _).le)
    (fun v _ => single_mgf (g v) (h₀ v) (hb v) (hm v) ht)

theorem centredSum_max (g : J → V → X → ℝ) (m : V → ℝ)
    (h₀ : ∀ j v z, 0 ≤ g j v z) (hb : ∀ j v z, g j v z ≤ b)
    (hm : ∀ j v, (𝔼 z, g j v z) ≤ m v) (ht : 0 < t) (hs : t * b ≤ 1/2)
    (pick : (V → X) → J) :
    (𝔼 z, |centredSum (g (pick z)) z|) ≤
      (Real.log (2 * Fintype.card J) + 2*t^2*b*∑ v, m v) / t := by
  refine finite_max_mgf (fun j => centredSum (g j)) pick ht ?_ ?_
  · exact fun j => centredSum_mgf _ m (h₀ j) (hb j) (hm j)
      (by rwa [abs_of_pos ht])
  · intro j
    simpa only [neg_sq] using centredSum_mgf (g j) m (h₀ j) (hb j) (hm j)
      (t := -t) (by rwa [abs_neg,abs_of_pos ht])

end SarnakK.RecordFit
