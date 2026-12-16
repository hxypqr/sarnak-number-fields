module

public import SarnakK.RaisingBridgeArchMoment

/-!
# Absorbing the common-character error at a small fixed power

For a budget D with a sufficiently high fixed power below the
primary scale, the periodic sum loses at most D to the power d+1
and the remaining bound is strictly below the witness threshold.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Malcev Frequency

open Hecke
variable {A : BallSupply K} {P : Finset (𝓞 K)} {a b B J i u H D R : ℕ}
    {L X β c : ℝ} {e : Coordinates K}

theorem arch_shift_loss {U Z ρ h : ℝ} (hu : 2 ≤ U) (hz : 1 ≤ Z)
    (_hr : 0 < ρ) (hr' : ρ ≤ Z⁻¹^2) (hh : h ≤ ρ) :
    ρ + U*ρ + Real.sqrt (ρ+h) ≤ U^3*Z⁻¹ := by
  have hu' : 1 ≤ U := by linarith
  have hu₀ := zero_lt_one.trans_le hu'
  have hz₀ := zero_lt_one.trans_le hz
  have hs : Real.sqrt (ρ+h) ≤ 2*Z⁻¹ := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity,by linarith only [hr',hh,sq_nonneg Z⁻¹]⟩
  have hl : ρ ≤ Z⁻¹ := hr'.trans (by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hz))
  have hm : 1+U+2 ≤ U^3 := by
    have ht := mul_le_mul_of_nonneg_right hu (show 0 ≤ U^2 by positivity)
    nlinarith only [ht,hu,sq_nonneg (U-2)]
  refine (add_le_add (add_le_add hl (mul_le_mul_of_nonneg_left hl hu₀.le)) hs).trans ?_
  exact (le_of_eq (show Z⁻¹+U*Z⁻¹+2*Z⁻¹ = (1+U+2)*Z⁻¹ by ring)).trans
    (mul_le_mul_of_nonneg_right hm (by positivity))

def archExponent (d J : ℕ) : ℕ := d+13+(12*J+3)

theorem arch_loss_bound {U A C R M V : ℝ} {d J : ℕ} (hu : 2 ≤ U) (hv : 0 < V)
    (_ha : 0 ≤ A) (ha' : A ≤ U) (hc : 0 ≤ C) (hc' : C ≤ U^3)
    (hr : 0 ≤ R) (hr' : R ≤ U^3*(U^(archExponent d J))⁻¹)
    (hm : 0 ≤ M) (hm' : M ≤ U^(12*J+3)) :
    U^(d+1)*(A*C^2*R*M*V) < V/U := by
  have hu' : 1 < U := by linarith
  have hu₀ := zero_lt_one.trans hu'
  calc
    _ ≤ U^(d+1)*(U*(U^3)^2*(U^3*(U^(archExponent d J))⁻¹)*U^(12*J+3)*V) := by
      gcongr
    _ = V/U^2 := by
      unfold archExponent
      rw [pow_add U (d+13),pow_add U d 13,pow_succ U d]
      field_simp
    _ < V/U := div_lt_div_of_pos_left hv hu₀ (by nlinarith only [hu',mul_lt_mul_of_pos_right hu' hu₀])

theorem MarkedWindow.arch_loss (hw : MarkedWindow a b B J i u H X)
    (hb : 1 < b) (hx : 1 < Real.log X) (hX : 0 < X)
    (hD : 2 ≤ D) (hi : D^(archExponent dK J*2) ≤ 2^i)
    {C₀ C : ℝ} (hc₀ : 0 ≤ C₀) (hc₀' : C₀ ≤ D) (hc : 0 ≤ C) (hc' : C ≤ (D:ℝ)^3)
    (hm : markSecond A P J u ≤ (D:ℝ)^(12*J+3)) :
    (D:ℝ)^(dK+1)*movingLoss A P J i u H D C₀ C X < X^dK/D := by
  have hd : (2:ℝ) ≤ D := by exact_mod_cast hD
  have hz : (1:ℝ) ≤ D := by linarith
  have he : (2:ℝ)^i ≤ H := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (hw.separated hb hx).le).trans hw.long
  have hi' : ((D:ℝ)^(archExponent dK J))^2 ≤ (2:ℝ)^i := by
    rw [← pow_mul]
    exact_mod_cast hi
  have ht := arch_shift_loss hd (one_le_pow₀ (n := archExponent dK J) hz)
    (by positivity : 0 < ((2:ℝ)^i)⁻¹)
    (by simpa only [one_div,inv_pow] using one_div_le_one_div_of_le (by positivity) hi')
    (by simpa only [one_div] using one_div_le_one_div_of_le (by positivity) he)
  unfold movingLoss
  exact arch_loss_bound hd (by positivity) hc₀ hc₀' hc hc' (by positivity) ht
    (Real.sqrt_nonneg _) hm

end SarnakK.PrimeTransfer
