module

public import SarnakK.HeckeBridgeAnnulus

/-!
# A common normalization for the square-root harmonic coordinates

The same scalar works on all blocks of a harmonic grid, including
zero words on unoccupied blocks. Dividing by it leaves a factor in
the unit interval whose oscillation is at most the square root of
the relative variation.
-/

@[expose] public section
noncomputable section
namespace SarnakK.WeightedDescent.Harmonic
open NumberField PrimeTransfer OrdinaryLaw
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

def amplitude (s : ℝ) (n : 𝓞 K) := Real.sqrt (OrdinaryLaw.mass n) / OrdinaryLaw.mass n / s

theorem amplitude_sq {s : ℝ} (n : 𝓞 K) :
    amplitude s n ^ 2 = (OrdinaryLaw.mass n)⁻¹ / s^2 := by
  rw [amplitude,div_pow,div_pow,Real.sq_sqrt (show 0 ≤ OrdinaryLaw.mass n from Nat.cast_nonneg _)]
  by_cases h : OrdinaryLaw.mass n = 0
  · simp [h]
  congr 1
  field_simp

theorem amplitude_mem {s : ℝ} (hs : 0 < s) {n : 𝓞 K}
    (h : (OrdinaryLaw.mass n)⁻¹ ≤ s^2) : amplitude s n ∈ Set.Icc (0:ℝ) 1 := by
  have hp : 0 ≤ amplitude s n := div_nonneg
    (div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)) hs.le
  have ht : amplitude s n ^ 2 ≤ 1 := by
    rw [amplitude_sq]
    exact (div_le_one (by positivity)).mpr h
  exact ⟨hp,by nlinarith only [ht]⟩

theorem amplitude_close {s δ ρ : ℝ} (hs : 0 < s) (hρ : 0 ≤ ρ)
    (hd : δ ≤ ρ^2) (hd' : δ ≤ 1) {n m : 𝓞 K}
    (hb : 2 * (OrdinaryLaw.mass m)⁻¹ ≤ s^2)
    (hv : |(OrdinaryLaw.mass n)⁻¹ - (OrdinaryLaw.mass m)⁻¹| ≤ δ * (OrdinaryLaw.mass m)⁻¹) :
    amplitude s m ∈ Set.Icc (0:ℝ) 1 ∧ amplitude s n ∈ Set.Icc (0:ℝ) 1 ∧
    |amplitude s n - amplitude s m| ≤ ρ := by
  have hm : 0 ≤ (OrdinaryLaw.mass m)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hm' : (OrdinaryLaw.mass m)⁻¹ ≤ s^2 := by linarith only [hb,hm]
  have ht := amplitude_mem hs hm'
  have hn := amplitude_mem (n:=n) hs (by
    linarith only [hb,(abs_le.mp hv).2,mul_le_mul_of_nonneg_right hd' hm])
  have hdiff : |amplitude s n ^ 2 - amplitude s m ^ 2| ≤ ρ^2 := by
    rw [amplitude_sq,amplitude_sq,← sub_div,abs_div,abs_of_pos (by positivity : 0 < s^2),
      div_le_iff₀ (by positivity)]
    exact hv.trans (mul_le_mul hd hm' hm (sq_nonneg _))
  refine ⟨ht,hn,?_⟩
  rw [← abs_of_nonneg hρ,← sq_le_sq]
  rcases le_total (amplitude s n) (amplitude s m) with h|h
  · nlinarith only [(abs_le.mp hdiff).1,mul_le_mul_of_nonneg_left h hn.1]
  · nlinarith only [(abs_le.mp hdiff).2,mul_le_mul_of_nonneg_left h ht.1]

variable {L Y C δ : ℝ} {h : ℕ} {e : Coordinates K}

def scale (K : Type) [Field K] [NumberField K] (C X : ℝ) :=
  Real.sqrt (2*C^2 / X^(Module.finrank ℚ K))

theorem grid_scale (G : AnnulusGrid e L Y h C δ) :
    0 < scale K C (h*Y) ∧ ∀ y : GridSet K L Y,
      2 * (OrdinaryLaw.mass ((h : 𝓞 K)*y.val))⁻¹ ≤ scale K C (h*Y)^2 := by
  have hc := G.scale_pos.trans_le G.scale_upper
  have hh := G.side
  have hy := G.large
  unfold scale
  refine ⟨by positivity,fun y => ?_⟩
  rw [Real.sq_sqrt (by positivity),← G.weight,Fintype.card_coe,card_cube,Nat.cast_pow,
    mul_pow]
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (mul_le_mul G.scale_upper (G.prob_le y) (G.prob_pos y).le hc.le)
    (by positivity)) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

end SarnakK.WeightedDescent.Harmonic
