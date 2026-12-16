module

public import SarnakK.DetectKLift

/-! # Straightening a normalized bracket by simultaneous approximation -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open NumberField Malcev Lifting Lifting.Transport Lifting.Transport.Recurrence
open PolynomialSpace PolynomialSpace.Short Periodic
open scoped Classical BigOperators

variable {I : Type} [Fintype I] {r B H L M P T : ℕ} {k : I → ℤ}
    {A : Finset ℕ} {ζ γ : I → ℝ} {x : ℕ → I → ℝ} {α β ε : ℝ}


def dot (ζ y : I → ℝ) := ∑ i, ζ i * y i

theorem dot_bound {z : ℝ} (hr : Fintype.card I ≤ M) (hx : Lift M γ x) (hz : 0 ≤ z)
    (hζ : ∀ i, |ζ i| ≤ z) (h : ℕ) : |dot ζ (x h)| ≤ (M:ℝ)*M*z := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : I, z*(M:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (hζ i) (hx h i).1 (by positivity) hz
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm z,mul_assoc (M:ℝ) M]
      gcongr

theorem Lift.approx (hx : Lift M γ x) (hr : Fintype.card I ≤ M)
    {q h : ℕ} {η : ℝ} (hk : ∀ i, |q*ζ i-k i| ≤ η) (hη : 0 ≤ η)
    (hit : |β + h*α + dot ζ (x h)| ≤ ε) :
    Near (q*β + h*(form k γ + q*α)) (q*ε+(M:ℝ)*M*η) := by
  obtain ⟨z,hz⟩ := hx.integral k h
  let y := fun i => (q:ℝ)*ζ i-k i
  have h₁ : dot y (x h) = q*dot ζ (x h)-form k (x h) := by
    change _ = _ - ∑ i, (k i:ℝ)*x h i
    simp only [dot,y,sub_mul,mul_assoc,Finset.mul_sum,Finset.sum_sub_distrib]
  have h₂ : q*β + h*(form k γ + q*α)-z =
      q*(β + h*α + dot ζ (x h))-dot y (x h) := by rw [h₁,hz]; ring
  refine ⟨z,?_⟩
  rw [h₂]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact add_le_add (mul_le_mul_of_nonneg_left hit (by positivity)) (dot_bound hr hx hη hk h)

end SarnakK.PrimeTransfer.MarkWave.OneParameter
