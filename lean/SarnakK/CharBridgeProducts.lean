module

public import SarnakK.CharBridgeClose

/-! # Disjoint lower translates and the displacement of a marked product -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open MeasureTheory CompactFourier

theorem band_dyadic_product {A : BallSupply K} {u : ℕ} {B X Y : ℝ}
    (hB : 0 < B) (hX : 0 < X) (hY : Y = X / ((2^u:ℕ):ℝ))
    {m q : 𝓞 K} (hm : m ∈ annulus K B Y) (hq : q ∈ A.T (2^u)) :
    m*q ∈ annulus K (2*B) X := by
  have hQ : 0 < ((2^u:ℕ):ℝ) := by positivity
  have hy : 0 < Y := hY.symm ▸ div_pos hX hQ
  have hs : ((2^u:ℕ):ℝ)⁻¹ • arch K q ∈ mixedBand K 2 := by
    intro v
    obtain ⟨h₁,h₂⟩ := (A.scaled _ q hq) v
    exact ⟨by rw [← one_div]; exact h₁.le,h₂.le⟩
  have he : X = ((2^u:ℕ):ℝ)*Y := by rw [hY,mul_div_cancel₀ _ hQ.ne']
  rw [← mixedBand_iff_annulus hX,he,mul_inv,mul_comm m,map_mul]
  rw [show (((2^u:ℕ):ℝ)⁻¹ * Y⁻¹) • (arch K q * arch K m) =
      (((2^u:ℕ):ℝ)⁻¹ • arch K q) * (Y⁻¹ • arch K m) by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul]]
  exact mixedBand_mul (by norm_num) hB hs ((mixedBand_iff_annulus hy).mpr hm)

namespace ArchPeriod.Smear
variable {R : ArchPeriod K} [MeasurableSpace R.Torus] {μ : Measure R.Torus} {r A : ℝ}
    (s : R.Smear μ r A)

theorem separated {B Y : ℝ} (hB : 0 < B) (hY : 0 < Y)
    (hR : (B*4)^2 < Real.exp R.step) (hr : 0 < r) (hr' : r ≤ 1/2)
    (hs : 6*B*Y*r < 1)
    (z : R.Torus) (x : 𝓞 K) (hx : x ∈ annulus K B Y)
    (y : 𝓞 K) (hy : y ∈ annulus K B Y)
    (h₁ : s.k ((R.point x)⁻¹*z) ≠ 0) (h₂ : s.k ((R.point y)⁻¹*z) ≠ 0) : x = y := by
  have ho : (1:R.Torus) ∈ R.ball r :=
    ⟨1,by change ‖(1:V)-1‖ < r; simpa using hr,map_one _⟩
  apply lattice_gap
  refine lt_of_le_of_lt ?_ hs
  exact R.close_bound hB hY hR hr' hx hy (s.small _ h₁) ho (s.small _ h₂) ho
    (by rw [mul_one ((R.point x)⁻¹*z),mul_one ((R.point y)⁻¹*z),
      mul_inv_cancel_left,mul_inv_cancel_left])

theorem products {U : BallSupply K} {u : ℕ} {B X Y : ℝ}
    (hB : 0 < B) (hX : 0 < X) (hY : Y = X / ((2^u:ℕ):ℝ))
    (hR : (2*B*4)^2 < Real.exp R.step) (hr : r ≤ 1/2)
    {m q n p : 𝓞 K} (hm : m ∈ annulus K B Y) (hq : q ∈ U.T (2^u))
    (hn : n ∈ annulus K B Y) (hp : p ∈ U.T (2^u))
    (h : Close s.k (R.point m * R.point q) (R.point n * R.point p)) :
    ‖arch K (m*q) - arch K (n*p)‖ ≤ 6*(2*B)*X*r := by
  have hy : 0 < Y := by rw [hY]; positivity
  rw [← R.point_mul (band_point_ne hB hy hm) (prime_sign (U.bounds _ _ hq).1).1,
    ← R.point_mul (band_point_ne hB hy hn) (prime_sign (U.bounds _ _ hp).1).1] at h
  obtain ⟨a,b,c,d,ha,hb,hc,hd,he⟩ := h
  exact R.close_bound (by positivity) hX hR hr (band_dyadic_product hB hX hY hm hq)
    (band_dyadic_product hB hX hY hn hp) (s.small _ ha) (s.small _ hb) (s.small _ hc)
    (s.small _ hd) he

end ArchPeriod.Smear
end SarnakK.PrimeTransfer
