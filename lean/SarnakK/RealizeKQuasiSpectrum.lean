module

public import SarnakK.RealizeKQuasiCost

/-!
# A local spectrum of polynomial logarithmic rank

The parameter b bounds the binary logarithm of the product of the
reciprocal density and the reciprocal squared Fourier threshold.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
open scoped Classical BigOperators

variable {G : Type} [AddCommGroup G] [Fintype G] {z b : ℕ} {f : G → ℂ}

theorem dyadic_spectrum (hz : 0 < z) (hb : 0 < b)
    (hc : Cost.signal z ≤ 2^b) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hu : (Cost.power z:ℝ)⁻¹ ≤ gowersPower 2 f) :
    ∃ (B : Finset G) (ψ : G → AddChar G ℂ) (S : Finset (AddChar G ℂ))
      (φ : G → AddChar G ℂ),
      ((2:ℝ)^b)⁻¹ * Fintype.card G ≤ (B.card:ℝ) ∧ S.card ≤ 2^40*b^5 ∧
      LocallyAdditive φ (bohr S (1/4)) ∧
      (∀ x ∈ B, ∀ y ∈ B, φ (x-y) = ψ x - ψ y) ∧
      ∀ t ∈ B, ((2:ℝ)^b)⁻¹ ≤ ‖coefficient (multiplicativeDiff f t) (ψ t)‖^2 := by
  have hp := Cost.power_pos hz
  have hs := Cost.subset_pos hz
  have hd : 0 < (Cost.power z:ℝ)⁻¹ := by positivity
  obtain ⟨H,ψ,hH,hψ,he⟩ := first_spectral_graph hf hd.le hu
  have he' : ((Cost.power z:ℝ)⁻¹/2 * ((Cost.power z:ℝ)⁻¹/2))^4 ≤ graphEnergy ψ H :=
    (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hH (by positivity)) _).trans (he H (Set.Subset.refl _))
  obtain ⟨B,hB,hb',hF⟩ := freiman_graph ψ (by decide : 0 < 6) (by positivity) he'
  change localDensity ((Cost.power z:ℝ)⁻¹) * _ ≤ _ at hb'
  rw [Cost.subset_inv] at hb'
  have h₁ : Cost.subset z ≤ 2^b :=
    (Nat.le_mul_of_pos_right _ (show 0 < 2*Cost.power z by positivity)).trans hc
  have h₂ : 2*Cost.power z ≤ 2^b := (Nat.le_mul_of_pos_left _ hs).trans hc
  have hm : ((2:ℝ)^b)⁻¹ * Fintype.card G ≤ (B.card:ℝ) :=
    (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity)
      (show (Cost.subset z:ℝ) ≤ 2^b by exact_mod_cast h₁)) (Nat.cast_nonneg _)).trans hb'
  obtain ⟨S,hS,hg⟩ := quasi_bogolyubov_fixed hb ((inv_mul_le_iff₀ (by positivity)).mp hm)
  refine ⟨B,ψ,S,localFrequency ψ B,hm,hS,?_,?_,?_⟩
  · exact fun x hx y hy hxy => hF.local_add (hg _ hx) (hg _ hy) (hg _ hxy)
  · exact fun x hx y hy => hF.local_sub hx hy
  intro t ht
  refine le_trans ?_ (hψ _ (hB _ ht))
  rw [show (Cost.power z:ℝ)⁻¹/2 = (2*Cost.power z:ℝ)⁻¹ by rw [mul_inv]; ring]
  exact inv_anti₀ (by positivity) (by exact_mod_cast h₂)

end SarnakK.Hecke.CoordinateInverse.Derivative.Quasi
