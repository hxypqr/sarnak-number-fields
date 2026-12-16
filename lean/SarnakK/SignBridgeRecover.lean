module

public import SarnakK.SignBridgeLocalProbe
public import SarnakK.SignBridgeConcatenation

/-!
# Recovering a positive global norm from a density of strong rows
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

variable {K : Type} [Field K] [NumberField K]

open DifferenceLaw

theorem recover_norm {D a b δ ε z M : ℝ} {q l : ℕ}
    (hD : 0 ≤ D) (hM : 0 < M) (hz : 0 < z) (hl : 0 < l)
    (hb : 0 ≤ b) (ha : 1 ≤ D*a) (h : a^q ≤ M*(b^l+δ+ε))
    (h₁ : δ ≤ z⁻¹) (h₂ : ε ≤ z⁻¹) (h₃ : 3 * D^q * M ≤ z) (h₄ : 1 ≤ z) :
    z⁻¹ ≤ b := by
  by_contra! hlt
  have he : 1 ≤ D^q * M * (b^l+δ+ε) := by
    have hh := one_le_pow₀ (n := q) ha
    rw [mul_pow] at hh
    rw [mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left h (by positivity))
  have hp : 0 < D := lt_of_le_of_ne hD (fun H => by rw [← H,zero_mul] at ha; linarith)
  have hle : b^l < z⁻¹ :=
    (pow_le_of_le_one hb (hlt.le.trans (inv_le_one_of_one_le₀ h₄)) hl.ne').trans_lt hlt
  have ht : 1 < D^q * M * (3 * z⁻¹) := he.trans_lt
    (mul_lt_mul_of_pos_left (by linarith only [hle,h₁,h₂]) (by positivity))
  rw [← mul_assoc,← div_eq_mul_inv,lt_div_iff₀ hz] at ht
  linarith only [h₃,ht]

theorem cube_power_nonneg (e : Coordinates K) {N : ℕ} (hN : 0 < N)
    (n : ℕ) (f : 𝓞 K → ℂ) : 0 ≤ complexBoxUniformity (cube e N) (rank (n+1)) f := by
  have := modRing_finite K (show 0 < 2*N by omega)
  let _ := Fintype.ofFinite (ModRing K (2*N))
  rw [rank_succ,← add_assoc,complexBoxUniformity]
  exact Real.rpow_nonneg (div_nonneg (complexCubeSum_nonneg
    (preservesDiff_cube e le_rfl) _ f) (by positivity)) _

end SarnakK.PrimeTransfer.MarkWave
