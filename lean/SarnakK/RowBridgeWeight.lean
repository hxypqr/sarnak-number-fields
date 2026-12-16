module

public import SarnakK.RowBridgeAdaptive

/-!
# Weighted concentration for a dictionary on one row
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

variable {V I J : Type} [Fintype V]
    [Fintype I] [DecidableEq I] [Fintype J] [Nonempty J] {Z : I → Type}
    [∀ i, Fintype (Z i)] [∀ i, Nonempty (Z i)] {b t : ℝ}

/-- The row index includes the reciprocal volume. Both the row and
the individual supports may be empty. -/
def rowChange (w a f : V → ℝ) : ℝ := ∑ v, w v * f v * (a v - 1)

def flagBudget (Z : I → Type) [∀ i, Fintype (Z i)] (n H : ℕ) (b t mass : ℝ) : ℝ :=
  (Real.log (2 * (n : ℝ)) + 2*t^2*(4*b)*(4*mass)) / t +
    ∑ i, 4 * ((H : ℝ) * (4*b)) * ((H : ℝ)^2 / (Fintype.card (Z i) : ℝ)^2)

theorem rowChange_bound (w a f : V → ℝ) {θ : ℝ}
    (hw : ∀ v, 0 ≤ w v) (hf : ∀ v, 0 ≤ f v) (h₄ : ∀ v, f v ≤ 4)
    (ht : 0 ≤ θ) (ha : ∀ v, |a v - 1| ≤ θ) :
    |rowChange w a f| ≤ 4*θ*∑ v, w v := by
  rw [rowChange,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
  rw [abs_mul,abs_of_nonneg (mul_nonneg (hw v) (hf v))]
  refine (mul_le_mul_of_nonneg_left (ha v) (mul_nonneg (hw v) (hf v))).trans ?_
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h₄ v) (hw v)) ht).trans_eq
    (by ring)

set_option maxHeartbeats 900000 in
theorem weighted_flags (r : ∀ i, V → Z i) (hr : ∀ i, Function.Injective (r i))
    (w : V → ℝ) (U : V → (∀ i, Z i) → ℝ) (f : J → V → ℝ)
    (hw : ∀ v, 0 ≤ w v) (hf : ∀ j v, 0 ≤ f j v) (h₄ : ∀ j v, f j v ≤ 4)
    (hU : ∀ v z, 0 ≤ U v z) (hb₀ : 0 ≤ b) (hb : ∀ v z, w v * U v z ≤ b)
    {θ : ℝ} (hθ : 0 ≤ θ) (hm : ∀ v, (𝔼 z, U v z) ≤ 1)
    (hl : ∀ v, 1 - θ ≤ 𝔼 z, U v z)
    (hdep : ∀ v z y, (∀ i, z i = r i v ↔ y i = r i v) → U v z = U v y)
    (ht : 0 < t) (hs : t * (4*b) ≤ 1/2) (pick : (∀ i, Z i) → J) :
    (𝔼 z, |rowChange w (fun v => U v z) (f (pick z))|) ≤
      flagBudget Z (Fintype.card J) (Fintype.card V) b t (∑ v, w v) + 4*θ*∑ v, w v := by
  let g (j : J) (v : V) (z : ∀ i, Z i) := w v * f j v * U v z
  let a (v : V) := 𝔼 z, U v z
  have h₀ (j v z) : 0 ≤ g j v z := mul_nonneg (mul_nonneg (hw v) (hf j v)) (hU v z)
  have h₁ (j v z) : g j v z ≤ 4*b := by
    unfold g
    rw [mul_right_comm,mul_comm 4]
    exact mul_le_mul (hb v z) (h₄ j v) (hf j v) hb₀
  have h₂ (j v) : (𝔼 z, g j v z) ≤ 4*w v := by
    unfold g
    rw [← Finset.mul_expect,mul_comm 4]
    exact (mul_le_of_le_one_right (mul_nonneg (hw v) (hf j v)) (hm v)).trans
      (mul_le_mul_of_nonneg_left (h₄ j v) (hw v))
  have h₃ (v : V) : |a v - 1| ≤ θ := by
    rw [abs_le]
    unfold a
    constructor <;> linarith only [hθ,hm v,hl v]
  have h := adaptive_flags r hr g (fun v => 4*w v) h₀ (by positivity) h₁ h₂
    (fun _ v z y hy => congrArg (_ * ·) (hdep v z y hy)) ht hs pick
  rw [← Finset.mul_sum] at h
  let C := 4*θ*∑ v, w v
  refine le_trans ?_ (add_le_add h (le_refl C))
  rw [← Fintype.expect_const (ι := ∀ i, Z i) C,← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun z _ => ?_
  have he : rowChange w (fun v => U v z) (f (pick z)) =
      centredSum (g (pick z)) (fun _ => z) + rowChange w a (f (pick z)) := by
    unfold rowChange centredSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [g,a,← Finset.mul_expect]
    ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add le_rfl
    (rowChange_bound _ _ _ hw (hf _) (h₄ _) hθ h₃))

end SarnakK.RecordFit
