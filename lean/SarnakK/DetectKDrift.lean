module

public import SarnakK.DetectKAbsolute

/-! # Absorbing the accumulated linear drift through a long dense-set gap -/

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


theorem drift {U : ℝ} (hm : 11 ≤ M) (hi : Fintype.card I ≤ M) (hl : 8*M^5 ≤ L)
    (ha : A ⊆ Finset.range L) (hd : L ≤ M^5*A.card)
    (hx : Lift M γ x) (hu : (M:ℝ)/L ≤ U) (hz : ∀ i, |ζ i| ≤ U)
    (hit : ∀ h ∈ A, |β+h*α+dot ζ (x h)| ≤ M/(L:ℝ)) :
    (L:ℝ)*|α| ≤ (M:ℝ)^10*U := by
  have hp : 0 ≤ U := (by positivity : (0:ℝ) ≤ M/L).trans hu
  have hm' : (11:ℝ) ≤ M := by exact_mod_cast hm
  have hu' : U ≤ (M:ℝ)*M*U := le_mul_of_one_le_left hp
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith))
  have h₁ (i : ℕ) (h : i ∈ A) : |β+i*α| ≤ 2*((M:ℝ)*M*U) := by
    have he := abs_sub (β+i*α+dot ζ (x i)) (dot ζ (x i))
    rw [add_sub_cancel_right] at he
    linarith [hit i h,dot_bound hi hx hp hz i]
  obtain ⟨i,hI,j,hJ,hij,_,hgap⟩ := Weyl.gap (by positivity) hl le_rfl ha hd
  have h₂ := (abs_sub _ _).trans (add_le_add (h₁ j hJ) (h₁ i hI))
  rw [add_sub_add_left_eq_sub,← sub_mul,← Nat.cast_sub hij.le,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)] at h₂
  have h₃ : (L:ℝ) ≤ 8*M^5*((j-i:ℕ):ℝ) := by exact_mod_cast hgap
  calc
    _ ≤ 8*(M:ℝ)^5*((j-i:ℕ):ℝ)*|α| := by gcongr
    _ ≤ 8*(M:ℝ)^5*(2*((M:ℝ)*M*U)+2*((M:ℝ)*M*U)) := by rw [mul_assoc _ ((j-i:ℕ):ℝ)]; gcongr
    _ = 32*(M:ℝ)^7*U := by ring
    _ ≤ _ := by
      rw [show 10 = 3+7 by rfl,pow_add]
      gcongr
      exact (by norm_num : (32:ℝ) ≤ 11^3).trans (pow_le_pow_left₀ (by positivity) hm' _)

def driftCost (r : ℕ) := 10*normalizeCost r + 1

theorem drift_budget (r : ℕ) (hm : 11 ≤ M) :
    8*M^5 ≤ M^driftCost r := by
  have hp : 0 < M := by omega
  exact (Nat.mul_le_mul_right _ (by omega : 8 ≤ M)).trans
    (by rw [← pow_succ']; exact Nat.pow_le_pow_right hp (by unfold driftCost normalizeCost; omega))

end SarnakK.PrimeTransfer.MarkWave.OneParameter
