module

public import SarnakK.RowBridgeWeight

/-!
# Averaging the conditional comparison costs
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {B X I : Type} [Fintype B] [Nonempty B] [Fintype X] [Nonempty X]
    [Fintype I] {b t θ : ℝ}

def primeBudget (n : ℕ) (b t θ m : ℝ) : ℝ :=
  (Real.log (2 * (n : ℝ)) + 2*t^2*(4*b)*(4*m)) / t + 4*θ*m

theorem primeBudget_mono (n : ℕ) (hb : 0 ≤ b) (ht : 0 < t) (hθ : 0 ≤ θ)
    {m m' : ℝ} (hm : m ≤ m') : primeBudget n b t θ m ≤ primeBudget n b t θ m' := by
  unfold primeBudget
  exact add_le_add (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity))) ht.le)
    (mul_le_mul_of_nonneg_left hm (by positivity))

theorem primeBudget_average (n : ℕ) (hb : 0 ≤ b) (ht : 0 < t) (hθ : 0 ≤ θ)
    (m : B → X → ℝ) (hm : (𝔼 a, 𝔼 x, m a x) ≤ 1) :
    (𝔼 a, 𝔼 x, primeBudget n b t θ (m a x)) ≤ primeBudget n b t θ 1 := by
  refine le_trans ?_ (primeBudget_mono n hb ht hθ hm)
  simp only [primeBudget,div_eq_inv_mul,Finset.expect_add_distrib,
    ← Finset.mul_expect,Fintype.expect_const,le_refl]

variable (Z : I → Type) [∀ i, Fintype (Z i)]

theorem flagBudget_length (n : ℕ) (hb : 0 ≤ b) (t m : ℝ) {h H : ℕ} (hh : h ≤ H) :
    flagBudget Z n h b t m ≤ flagBudget Z n H b t m := by
  unfold flagBudget
  refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
  have h' := (Nat.cast_le (α := ℝ)).mpr hh
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h' (by positivity))
      (by norm_num))
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) h' 2) (by positivity))
    (by positivity) (by positivity)

theorem flagBudget_average (n : ℕ) (hb : 0 ≤ b) (ht : 0 < t) (hθ : 0 ≤ θ)
    (m : B → X → ℝ) (hm : (𝔼 a, 𝔼 x, m a x) ≤ 1)
    {h : B → X → ℕ} {H : ℕ} (hh : ∀ a x, h a x ≤ H) :
    (𝔼 a, 𝔼 x, (flagBudget Z n (h a x) b t (m a x) + 4*θ*m a x)) ≤
      flagBudget Z n H b t 1 + 4*θ := by
  refine (Finset.expect_le_expect (fun a _ => Finset.expect_le_expect (fun x _ =>
    add_le_add (flagBudget_length Z n hb t (m a x) (hh a x)) (le_refl (4*θ*m a x))))).trans ?_
  let d := ∑ i, 4 * ((H : ℝ) * (4*b)) *
    ((H : ℝ)^2 / (Fintype.card (Z i) : ℝ)^2)
  have he (u : ℝ) : flagBudget Z n H b t u + 4*θ*u = primeBudget n b t θ u + d := by
    unfold flagBudget primeBudget d
    ring
  conv_rhs => rw [← mul_one (4*θ),he]
  simp only [he,Finset.expect_add_distrib,Fintype.expect_const]
  exact add_le_add (primeBudget_average n hb ht hθ m hm) le_rfl

end SarnakK.RecordFit
