module

public import SarnakK.RaisingBridgeSmoothRate
public import SarnakK.RaisingBridgeOpenMoment

/-!
# Quantitative thresholds for graph extraction

For a fixed geometry the only new losses are polynomial in the
inverse requested accuracy. A sufficiently large prime index then
controls both the diagonal and the smooth cutoff.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open Hecke
variable {A : BallSupply K}

theorem graph_threshold {C D : ℝ} (hC : 0 < C) (hD : 0 < D)
    {δ : ℕ → ℝ} (hd : ∀ j, 0 < δ j)
    (hb : RealTowerBound (fun j => (δ j)⁻¹)) :
    ∃ θ : ℕ → ℝ, (∀ j, 0 < θ j) ∧ RealTowerBound (fun j => (θ j)⁻¹) ∧
      ∀ j, θ j * C ≤ δ j/2 ∧ D * θ j ≤ (δ j/2)^2 := by
  let R (j : ℕ) := C * (δ j/2)⁻¹ + D * ((δ j/2)⁻¹)^2
  have hp (j) := half_pos (hd j)
  have hR (j) : 0 < R j := by have := hp j; unfold R; positivity
  have h₁ := (RealTowerBound.const C).mul hb.inv_half (fun j => (inv_pos.mpr (hp j)).le)
  have h₂ := (RealTowerBound.const D).mul
    (hb.inv_half.pow (fun j => (inv_pos.mpr (hp j)).le) 2) (fun _ => sq_nonneg _)
  refine ⟨fun j => (R j)⁻¹,fun j => inv_pos.mpr (hR j),?_,?_⟩
  · simpa only [inv_inv] using h₁.add h₂
  intro j
  have hj := hp j
  have hδ := hd j
  constructor
  · rw [← div_eq_inv_mul,div_le_iff₀ (hR j)]
    exact le_trans (le_of_eq (show C = δ j/2 * (C * (δ j/2)⁻¹) by field_simp))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hj.le)
  rw [← div_eq_mul_inv,div_le_iff₀ (hR j)]
  exact le_trans (le_of_eq (show D = (δ j/2)^2 * (D * ((δ j/2)⁻¹)^2) by field_simp))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

theorem ThinBall.enough (ha : ThinBall A) :
    ∀ᶠ u : ℕ in atTop, 0 < smoothMass A (stripBump A u) u ∧
      realMass (A.T (2^u)) ≤ 2*smoothMass A (stripBump A u) u ∧
      (u:ℝ)+1 ≤ (A.T (2^u)).card := by
  obtain ⟨C,hC,h⟩ := ha.smooth
  filter_upwards [h,whole_count A,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*C))] with u hu ht hc
  have hm := (smoothMass_bounds A (stripBump A u) u).2
  have hsmall : C/((u:ℝ)+1)^2 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) u]
  have hmul := mul_le_mul_of_nonneg_right hsmall (hu.1.le.trans hm)
  exact ⟨hu.1,by linarith only [hu.2,hmul],ht⟩

theorem MarkedWindow.long {a b B J i u H : ℕ} {X : ℝ}
    (h : MarkedWindow a b B J i u H X) : 2^u ≤ H := by
  have hu : (2:ℝ)^u ≤ H :=
    (le_self_pow₀ (one_le_pow₀ (by norm_num : 1 ≤ (2:ℝ))) (by decide : 20 ≠ 0)).trans h.side_lower
  exact_mod_cast hu

end SarnakK.PrimeTransfer
