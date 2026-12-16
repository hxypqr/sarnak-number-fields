module

public import SarnakK.EntropyProjection

/-!
# Covariance of the errors of two messages

Inside the cross term the other centered reading is known after one
extra message is revealed. Project the first reading onto that larger
field, then apply the mean-square gain estimate. A free real multiplier
allows Cauchy-Schwarz to be optimized after summing the row weights.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Information
open scoped Classical

variable {A X O R : Type} [Fintype A] [Fintype X]

theorem reading_bound (p : X → ℝ) (a : X → A) (o : X → O) (hp : ∀ y, 0 ≤ p y)
    (f : A → ℝ) (hf : ∀ v, |f v| ≤ 1) (x : X) : |reading p a o f x| ≤ 1 := by
  have h0 : 0 ≤ fiberMass p o x := Finset.sum_nonneg fun y _ =>
    by split <;> first | exact hp y | exact le_rfl
  rcases h0.eq_or_lt with he|he
  · simp [reading,posterior,← he]
  have hm : ∑ v, posterior p a o x v = 1 := by
    unfold posterior
    rw [← Finset.sum_div,Finset.sum_comm]
    refine (div_eq_one_iff_eq he.ne').mpr ?_
    unfold fiberMass
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : o y = o x <;> simp [hy]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hm.le)
  refine Finset.sum_le_sum fun v _ => ?_
  have hv : 0 ≤ posterior p a o x v :=
    div_nonneg (Finset.sum_nonneg fun y _ =>
      by split_ifs <;> first | exact hp y | exact le_rfl) he.le
  rw [abs_mul,abs_of_nonneg hv]
  exact mul_le_of_le_one_right hv (hf v)

theorem reading_congr (p : X → ℝ) (a : X → A) (o : X → O) (f : A → ℝ)
    {x y : X} (he : o x = o y) : reading p a o f x = reading p a o f y := by
  unfold reading
  rw [posterior_congr p a o he]

def residual (p : X → ℝ) (a : X → A) (o : X → O) (f : A → ℝ) (x : X) : ℝ :=
  f (a x) - reading p a o f x

theorem residual_bound (p : X → ℝ) (a : X → A) (o : X → O) (hp : ∀ y, 0 ≤ p y)
    (f : A → ℝ) (hf : ∀ v, |f v| ≤ 1) (x : X) : |residual p a o f x| ≤ 2 := by
  exact (abs_sub _ _).trans ((add_le_add (hf (a x)) (reading_bound p a o hp f hf x)).trans
    (by norm_num))

theorem project_cross (p : X → ℝ) (a : X → A) (o : X → O) (r : X → R)
    (hp : ∀ x, 0 ≤ p x) (f : A → ℝ) (z : X → ℝ)
    (hz : ∀ x y, r x = r y → z x = z y) :
    (∑ x, p x * (residual p a o f x * z x)) =
      ∑ x, p x * ((reading p a r f x - reading p a o f x) * z x) := by
  have h := posterior_transfer p a r hp (fun x v => f v * z x)
    (fun x y h => by rw [hz x y h])
  simp only [← mul_assoc,← Finset.sum_mul] at h
  simp only [residual,reading,sub_mul,mul_sub,Finset.sum_sub_distrib,← mul_assoc,← Finset.sum_mul]
  rw [h]

theorem cross_bound (p : X → ℝ) (a : X → A) (o : X → O) (r : X → R)
    (hp : ∀ x, 0 ≤ p x) (h1 : ∑ x, p x = 1) (hr : ∀ x y, r x = r y → o x = o y)
    (f : A → ℝ) (hf : ∀ v, |f v| ≤ 1)
    (z : X → ℝ) (hz : ∀ x y, r x = r y → z x = z y) (hb : ∀ x, |z x| ≤ 2) (t : ℝ) :
    2 * t * (∑ x, p x * (residual p a o f x * z x)) ≤
      t ^ 2 + 8 * (conditionalEntropy p a o - conditionalEntropy p a r) := by
  rw [project_cross p a o r hp f z hz]
  let d (x : X) := reading p a r f x - reading p a o f x
  have h (x : X) : 2 * t * (d x * z x) ≤ t ^ 2 + 4 * d x ^ 2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hb x) 2
    rw [sq_abs] at hh
    nlinarith only [sq_nonneg (t * z x - 4 * d x),
      mul_le_mul_of_nonneg_left hh (sq_nonneg t)]
  have hh : 2 * t * (∑ x, p x * (d x * z x)) ≤ t ^ 2 + 4 * ∑ x, p x * d x ^ 2 := by
    calc
      _ ≤ ∑ x, (p x * t ^ 2 + 4 * (p x * d x ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        linarith only [mul_le_mul_of_nonneg_left (h x) (hp x)]
      _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,h1,one_mul,← Finset.mul_sum]
  have hg := projection_gain p a o r hp hr f hf
  unfold d at hh
  linarith only [hh,hg]

end SarnakK.Information
