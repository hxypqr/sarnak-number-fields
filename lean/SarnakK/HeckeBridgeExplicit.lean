module

public import SarnakK.HeckeBridgeWaves

/-!
# Explicit error budgets for the terminal tower
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField PrimeTransfer Amplification
open scoped Classical

variable {J : ℕ} {B R δ : ℝ} (d : Parameters J B R δ)

def atomCutoff (C : ℝ) : ℝ :=
  B * (d.δ ^ 2 / 2) ^ J / waveBudget C (d.δ ^ 2) R⁻¹ d.N / 2

def liftCutoff (G : ℝ) : ℝ :=
  min 1 ((d.t * d.δ ^ 2 / 100)^2 / (20 * (G+1)))

theorem explicit_cutoffs (hB : 0 < B) (hR : 0 < R)
    (C : ℝ) {G : ℝ} (hG : 0 ≤ G) :
    0 < atomCutoff d C ∧
    waveBudget C (d.δ ^ 2) R⁻¹ d.N * atomCutoff d C < B * (d.δ ^ 2 / 2)^J ∧
    0 < liftCutoff d G ∧ liftCutoff d G ≤ 1 ∧
    5 * (4 * liftCutoff d G * G + 4 * liftCutoff d G) ≤ (d.t * d.δ ^ 2 / 100)^2 := by
  have ht := d.t_pos
  have hd := d.δ_pos
  have hc : 0 < waveBudget C (d.δ ^ 2) R⁻¹ d.N := by
    unfold waveBudget
    positivity
  unfold atomCutoff liftCutoff
  refine ⟨by positivity,?_,by positivity,min_le_left _ _,?_⟩
  · rw [← mul_div_assoc,mul_div_cancel₀ _ hc.ne']
    exact half_lt_self (by positivity)
  · have hh := (le_div_iff₀ (by positivity : 0 < 20 * (G+1))).mp
      (min_le_right (1 : ℝ) ((d.t * d.δ^2 / 100)^2 / (20*(G+1))))
    linarith only [hh]

end SarnakK.Hecke
