module

public import SarnakK.PlaneKBohrFourier

/-!
# A Fourier coefficient detected by a weighted convolution

No pointwise bound on either weight is needed. Two second-moment
bounds suffice by Parseval and the arithmetic-geometric mean inequality.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open Finset
open scoped Classical BigOperators ComplexConjugate _root_.Pointwise

variable {G : Type} [AddCommGroup G] [Fintype G] {δ : ℝ} {f : G → ℂ}

theorem product_coefficients (a b c : G → ℂ) :
    (𝔼 u, 𝔼 v, a u*b v*c (u+v)) =
      ∑ χ : AddChar G ℂ, coefficient a χ * coefficient b χ * coefficient c (-χ) := by
  have h (u v : G) : c (u+v) =
      ∑ χ : AddChar G ℂ, coefficient c (-χ) * (χ u * χ v) := by
    rw [← neg_neg (u+v),← fourier_shift c (-(u+v))]
    refine Finset.sum_equiv (Equiv.neg _) (by simp) fun χ _ => ?_
    change coefficient c χ * χ (-(u+v)) =
      coefficient c (- -χ) * ((-χ) u * (-χ) v)
    rw [neg_neg,← AddChar.map_add_eq_mul,AddChar.neg_apply]
  simp_rw [h,Finset.mul_sum,Finset.expect_sum_comm]
  refine Finset.sum_congr rfl fun χ _ => ?_
  let z := coefficient c (-χ)
  have h' (u v : G) : a u*b v*(coefficient c (-χ)*(χ u*χ v)) =
      (a u*χ u)*(b v*χ v)*z := by unfold z; ring
  simp_rw [h']
  rw [show coefficient a χ = 𝔼 u, a u * χ u from rfl,
    show coefficient b χ = 𝔼 v, b v * χ v from rfl,Finset.expect_mul,Finset.expect_mul]
  exact Finset.expect_congr rfl fun u _ => by rw [← Finset.expect_mul,← Finset.mul_expect]

theorem convolution_frequency {a b c : G → ℂ} {K δ : ℝ}
    (ha : (𝔼 x, ‖a x‖^2) ≤ K) (hb : (𝔼 x, ‖b x‖^2) ≤ K)
    (_hd : 0 < δ) (h : δ ≤ ‖𝔼 u, 𝔼 v, a u*b v*c (u+v)‖) :
    ∃ χ : AddChar G ℂ, δ/K ≤ ‖coefficient c χ‖ := by
  obtain ⟨χ,_,hχ⟩ := Finset.exists_max_image Finset.univ
    (fun ψ : AddChar G ℂ => ‖coefficient c ψ‖) Finset.univ_nonempty
  have hk := le_trans (Finset.expect_nonneg (fun _ _ => sq_nonneg _)) ha
  refine ⟨χ,?_⟩
  rcases hk.eq_or_lt with h₀|h₀
  · rw [← h₀,div_zero]; exact norm_nonneg _
  rw [div_le_iff₀ h₀,mul_comm]
  rw [product_coefficients] at h
  refine h.trans ((norm_sum_le _ _).trans ?_)
  have h₁ : ∑ ψ : AddChar G ℂ, ‖coefficient a ψ‖*‖coefficient b ψ‖ ≤ K := by
    calc
      _ ≤ ∑ ψ : AddChar G ℂ, (‖coefficient a ψ‖^2 + ‖coefficient b ψ‖^2)/2 :=
        Finset.sum_le_sum (fun ψ _ => by
          nlinarith [sq_nonneg (‖coefficient a ψ‖ - ‖coefficient b ψ‖)])
      _ ≤ K := by rw [← Finset.sum_div,Finset.sum_add_distrib,parseval,parseval]; linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ψ _ => ?_
  rw [norm_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hχ (-ψ) (Finset.mem_univ _)) (by positivity)

end SarnakK.Hecke.CoordinateInverse.Derivative
