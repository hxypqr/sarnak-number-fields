module

public import SarnakK.RealizeKFiltered
public import SarnakK.InverseOrders

/-!
# The order-two inverse theorem on a finite additive group

The Fourier coefficient of the autocorrelation is the squared
modulus of the original coefficient. Summing over all characters
gives Parseval, then the exact fourth-moment formula.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [AddCommGroup G] [Fintype G]

def coefficient (f : G → ℂ) (χ : AddChar G ℂ) := 𝔼 x, f x * χ x

def autocorrelation (f : G → ℂ) (h : G) := 𝔼 x, multiplicativeDiff f h x

theorem sum_coefficient (f : G → ℂ) : ∑ χ : AddChar G ℂ, coefficient f χ = f 0 := by
  have hn : (Fintype.card G:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [coefficient,Fintype.expect_eq_sum_div_card,← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,AddChar.sum_apply_eq_ite,mul_ite,mul_zero]
  simp [hn]

theorem coefficient_auto (f : G → ℂ) (χ : AddChar G ℂ) :
    coefficient (autocorrelation f) χ = coefficient f χ * conj (coefficient f χ) := by
  have hc : conj (coefficient f χ) = 𝔼 y, conj (f y * χ y) := by
    simp only [coefficient,Fintype.expect_eq_sum_div_card,map_div₀,map_sum,map_natCast]
  rw [hc,Finset.mul_expect]
  unfold coefficient autocorrelation
  simp_rw [Finset.expect_mul]
  rw [Finset.expect_comm]
  refine Finset.expect_congr rfl fun x _ => ?_
  refine Fintype.expect_equiv (Equiv.addLeft x) _ _ fun h => ?_
  change multiplicativeDiff f h x * χ h = f (x+h) * χ (x+h) * conj (f x * χ x)
  rw [multiplicativeDiff,map_mul,← χ.map_neg_eq_conj]
  have hs : χ (x+h) * χ (-x) = χ h := by rw [← χ.map_add_eq_mul]; congr 1; abel
  rw [← hs]
  ring

theorem parseval (f : G → ℂ) :
    ∑ χ : AddChar G ℂ, ‖coefficient f χ‖^2 = 𝔼 x, ‖f x‖^2 := by
  have he := sum_coefficient (autocorrelation f)
  simp only [coefficient_auto,autocorrelation,multiplicativeDiff,add_zero,Complex.mul_conj'] at he
  apply Complex.ofReal_injective
  simpa only [Fintype.expect_eq_sum_div_card,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_pow] using he

theorem fourth_moment (f : G → ℂ) :
    gowersPower 1 f = ∑ χ : AddChar G ℂ, ‖coefficient f χ‖^4 := by
  change (𝔼 h, ‖autocorrelation f h‖^2) = _
  rw [← parseval]
  refine Finset.sum_congr rfl fun χ _ => ?_
  rw [coefficient_auto,norm_mul,Complex.norm_conj]
  ring

theorem gowers_two_inverse {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1)
    {δ : ℝ} (hu : δ^4 ≤ gowersPower 1 f) :
    ∃ χ : AddChar G ℂ, δ^2 ≤ ‖coefficient f χ‖ := by
  obtain ⟨χ,_,hm⟩ := Finset.exists_max_image Finset.univ
    (fun χ : AddChar G ℂ => ‖coefficient f χ‖) Finset.univ_nonempty
  refine ⟨χ,le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (norm_nonneg _) ?_⟩
  have hsum : ∑ ψ : AddChar G ℂ, ‖coefficient f ψ‖^2 ≤ 1 := by
    rw [parseval]
    exact Finset.expect_le Finset.univ_nonempty fun x _ => pow_le_one₀ (norm_nonneg _) (hf x)
  calc
    (δ^2)^2 = δ^4 := by ring
    _ ≤ _ := hu
    _ = _ := fourth_moment f
    _ ≤ ∑ ψ : AddChar G ℂ, ‖coefficient f χ‖^2 * ‖coefficient f ψ‖^2 := by
      refine Finset.sum_le_sum fun ψ hψ => ?_
      rw [show (4:ℕ) = 2+2 from rfl,pow_add]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm ψ hψ) 2)
        (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_of_le_one_right (by positivity) hsum

end SarnakK.Hecke.CoordinateInverse
