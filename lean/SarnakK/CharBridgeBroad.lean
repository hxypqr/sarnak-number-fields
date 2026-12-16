module

public import SarnakK.CharBridgeHighAngular
public import SarnakK.CharBridgeConductor

/-! # Uniform disk exponents measured directly on an archimedean ball -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

/-- Polynomial disk growth with local control on the character at infinity. -/
def BroadAt (K : Type) [Field K] [NumberField K] (C : ℝ) : Prop :=
    ∀ {b : ℕ}, 0 < b → ∀ φ : mixedEmbedding.mixedSpace K → ℂ, Angular φ →
    ∀ χ : HeckeCharacter K, MatchesRay b φ χ → ∀ D : Regularized χ,
    ∀ H : ℝ, 1 ≤ H → (∀ x : (mixedEmbedding.mixedSpace K)ˣ, ‖x.val-1‖ < H⁻¹ →
      ‖φ x.val-1‖ ≤ 3/2) → DiskGrowth D (2 * (b:ℝ)) H C

def BroadGrowth (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ BroadAt K C

theorem polar_mode_value (σ τ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (ν : AngMode K)
    (x : Vˣ) :
    normMode t (angularFamily (σ * τ) ν) x.val =
      (((polarChar σ t x) * (τ (direction x.val) * liftMode ν (direction x.val)) : Circle):ℂ) := by
  let y := direction x.val
  change (((σ y * τ y * liftMode ν y : Circle):ℂ) * normOsc t (mixedEmbedding.norm x.val)) =
    (((σ y * Circle.exp (Real.log (mixedEmbedding.norm x.val) * t)) *
     (τ y * liftMode ν y) : Circle) : ℂ)
  rw [normOsc_circle t (unitNorm_pos x),← Circle.coe_mul]
  congr 1
  ac_rfl

set_option maxHeartbeats 900000 in
theorem polar_mode_near {σ τ : ↥(normOne K) →ₜ* Circle} {t N δ : ℝ}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hτ : ∀ y, ‖((τ⁻¹) y:ℂ)-1‖ ≤ N * ‖y.val.val-1‖)
    (h : NearChar (polarChar σ t) δ 1) (ν : AngMode K)
    (x : Vˣ) (hx : ‖x.val-1‖ < ((1024*N*δ⁻¹)*(1+(angHeight ν:ℝ)))⁻¹) :
    ‖normMode t (angularFamily (σ * τ) ν) x.val - 1‖ ≤ 3/2 := by
  have hN' := zero_lt_one.trans_le hN
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,inv_div] at hx
  have h₀ := (lt_div_iff₀ (by positivity)).mp hx
  have ha : ‖x.val-1‖*1024 < δ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h₀
    exact (le_mul_of_one_le_right (by norm_num) hN).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  have hb : ‖x.val-1‖ ≤ 1/2 := by linarith [norm_nonneg (x.val - 1)]
  let y := direction x.val
  have hy : ‖y.val.val-1‖ ≤ 4*‖x.val-1‖ := direction_distance hb
  have hn : (3:ℝ)^4*‖y.val.val-1‖ < 1/(1+(angHeight ν:ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have he := le_mul_of_one_le_right (by positivity :
      0 ≤ ‖x.val-1‖*(1+(angHeight ν:ℝ))) hN
    nlinarith [mul_le_mul_of_nonneg_right hy
      (by positivity : 0 ≤ 1 + (angHeight ν:ℝ)),norm_nonneg (x.val-1)]
  have hν : ‖(liftMode ν y:ℂ)-1‖ ≤ 1/8 := by linarith [mode_oscillation ν 4 y hn]
  have hτ' : ‖(τ y:ℂ)-1‖ ≤ 1/8 := by
    have he := le_mul_of_one_le_right (by positivity : 0 ≤ N*‖x.val-1‖)
      (le_add_of_nonneg_right (Nat.cast_nonneg (angHeight ν)))
    have hc := (hτ y).trans (mul_le_mul_of_nonneg_left hy hN'.le)
    change ‖(((τ y)⁻¹:Circle):ℂ)-1‖ ≤ _ at hc
    rw [← one_div,circle_distance,Circle.coe_one, norm_sub_rev] at hc
    linarith [mul_nonneg hN'.le (norm_nonneg (x.val-1))]
  rw [polar_mode_value]
  have hp := h x (by linarith [norm_nonneg (x.val - 1)])
  exact (circle_mul_distance (polarChar σ t x) (τ y * liftMode ν y)).trans
    ((add_le_add hp (circle_mul_distance _ _)).trans (by linarith))

theorem BroadAt.polar {C : ℝ} (hC : BroadAt K C) {b : ℕ} (hb : 0 < b)
    {σ τ : ↥(normOne K) →ₜ* Circle} {t N δ : ℝ}
    (hN : 1 ≤ N) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hτ : ∀ y, ‖((τ⁻¹) y:ℂ)-1‖ ≤ N * ‖y.val.val-1‖)
    (h : NearChar (polarChar σ t) δ 1)
    {ν : AngMode K} {χ : HeckeCharacter K} (D : Regularized χ)
    (hχ : MatchesRay b (normMode t (angularFamily (σ * τ) ν)) χ) :
    DiskGrowth D (2*(b:ℝ)) ((1024*N*δ⁻¹)*(1+(angHeight ν:ℝ))) C := by
  refine hC hb _ ((angularLift_angular _).normMode t) χ hχ D _ ?_
    (polar_mode_near hN hδ hδ' hτ h ν)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hN)
      (one_le_inv₀ hδ |>.mpr hδ')) (le_add_of_nonneg_right (Nat.cast_nonneg _))

end SarnakK.Hecke