module

public import SarnakK.SeedSites
public import SarnakK.SeedRoom

/-!
# Keeping the approximation tolerance independent of the prime lists
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Filter Finset NumberField
open scoped Classical

open OrdinaryLaw PrimeTransfer Metric MeasureTheory
variable {K : Type} [Field K] [NumberField K]
    {e : Coordinates K} {T : ℕ → ℝ} {U : Ultrafilter ℕ}
    {W : EntropyWindow e T U} {m : ℕ} {R : ℝ}
local notation "dK" => Module.finrank ℚ K
local notation "X" => (Fin (Module.finrank ℚ K) → ℝ)

def fitTolerance (K : Type) [Field K] [NumberField K] (ε : ℝ) :=
  ε / (4*(base K:ℝ)^2)

def tailTolerance (k : ℕ) (ε : ℝ) := ε / (4*((k:ℝ)+2))

theorem fitTolerance_pos (K : Type) [Field K] [NumberField K] {ε : ℝ} (hε : 0 < ε) :
    0 < fitTolerance K ε := by
  have hb := lt_trans zero_lt_one (base_gt K)
  unfold fitTolerance
  positivity

theorem tailTolerance_pos (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    0 < tailTolerance k ε := by unfold tailTolerance; positivity

theorem tailTolerance_pair (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    tailTolerance k ε + tailTolerance k ε ≤ ε := by
  unfold tailTolerance
  rw [← add_div,div_le_iff₀ (by positivity)]
  nlinarith only [hε,mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) k)]

theorem InitialShape.transfer (h : InitialShape W m R)
    (hT : Tendsto T (U : Filter ℕ) atTop) (hR : 1 ≤ R) :
    (normCap K m:ℝ) / W.law.real Set.univ ≤ (base K:ℝ)^2 := by
  rw [div_le_iff₀ W.positive,h.volume hT,cap_scale]
  have hp : 1 ≤ (2*R)^dK := one_le_pow₀ (by linarith)
  nlinarith only [mul_le_mul_of_nonneg_left hp
    (show 0 ≤ (normScale K m:ℝ)*(base K:ℝ)^2 by positivity)]

theorem InitialShape.total_error (h : InitialShape W m R)
    (hT : Tendsto T (U : Filter ℕ) atTop) (hR : 1 ≤ R)
    {ε x : ℝ} (hε : 0 < ε) {k : ℕ} (hx : x ≤ tailTolerance k ε)
    (hm : (m:ℝ)⁻¹ ≤ tailTolerance k ε) :
    2 * (((normCap K m:ℝ) / W.law.real Set.univ) * fitTolerance K ε +
      k*x) + 4*(m:ℝ)⁻¹ ≤ ε := by
  have hb : 0 < (base K:ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one (base_gt K))
  have ht := mul_le_mul_of_nonneg_right (h.transfer hT hR) (fitTolerance_pos K hε).le
  have h₁ : (base K:ℝ)^2 * fitTolerance K ε = ε/4 := by
    unfold fitTolerance
    field_simp
  have h₂ : (2*k+4 : ℝ)*tailTolerance k ε = ε/2 := by
    unfold tailTolerance
    field_simp
    ring
  linarith only [ht,h₁,h₂,hm,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) k)]

end SarnakK.Seed
