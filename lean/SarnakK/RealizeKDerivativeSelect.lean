module

public import SarnakK.RealizeKDerivativeHeavy

/-!
# A dense partial graph in a family of spectra

A large average order-two power yields a frequency on a positive
proportion of the family members. Both density and squared Fourier
magnitude are at least half the original power.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative
open scoped Classical BigOperators

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] [Nonempty I]

theorem two_to_coefficient {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) :
    ∃ χ : AddChar G ℂ, gowersPower 1 f ≤ ‖coefficient f χ‖^2 := by
  let p := gowersPower 1 f
  have hp : 0 ≤ p := gowersPower_nonneg _ _
  have he : (Real.sqrt (Real.sqrt p))^4 = p := by
    rw [show (4:ℕ) = 2*2 from rfl,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt hp]
  obtain ⟨χ,hχ⟩ := gowers_two_inverse hf he.le
  refine ⟨χ,?_⟩
  rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at hχ
  exact (Real.sq_sqrt hp).ge.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hχ 2)

theorem select_spectrum {g : I → G → ℂ} (hg : ∀ i x, ‖g i x‖ ≤ 1)
    {δ : ℝ} (hu : δ ≤ 𝔼 i, gowersPower 1 (g i)) :
    ∃ H : Set I, ∃ ψ : I → AddChar G ℂ, δ/2 ≤ density H ∧
      ∀ i ∈ H, δ/2 ≤ ‖coefficient (g i) (ψ i)‖^2 := by
  choose ψ hψ using fun i => two_to_coefficient (hg i)
  let H : Set I := { i | δ/2 ≤ ‖coefficient (g i) (ψ i)‖^2 }
  refine ⟨H,ψ,?_,fun _ h => h⟩
  have hp : 0 ≤ δ/2 ∨ δ/2 ≤ 0 := le_total _ _
  rcases hp with hp|hp
  · have hb : (𝔼 i, gowersPower 1 (g i)) ≤ density H + δ/2 := by
      rw [density,← Fintype.expect_const (ι := I) (δ/2),← Finset.expect_add_distrib]
      refine Finset.expect_le_expect fun i _ => (hψ i).trans ?_
      split
      · exact (pow_le_one₀ (norm_nonneg _) (coefficient_bound (hg i) _)).trans
          (le_add_of_nonneg_right hp)
      next hi =>
        rw [zero_add]
        exact (lt_of_not_ge hi).le
    linarith
  exact hp.trans (density_nonneg _)

end SarnakK.Hecke.CoordinateInverse.Derivative
