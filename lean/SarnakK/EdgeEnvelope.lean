module

public import SarnakK.EdgeSeries
public import SarnakK.EdgeSlabCount

/-!
# A fixed square-summable envelope for all resonant prime main terms
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

include μ in
set_option maxHeartbeats 1200000 in
theorem polar_envelope {L B : ℝ} (hL : 0 < L) (hB : 0 ≤ B) :
    ∃ M : (R.Torus →ₜ* Circle) → ℝ, (∀ χ, 0 ≤ M χ) ∧
      Summable (fun χ => 2*M χ^2) ∧
      ∀ χ : R.Torus →ₜ* Circle, ∀ (σ : ↥(normOne K) →ₜ* Circle) (t : ℝ) (n : ℕ),
        χ.comp R.project = polarChar σ t → AngularQuiet σ L n →
        B/(1+(n:ℝ))^(dK+5)/(1+t^2)^2 ≤ M χ := by
  obtain ⟨C,hC,h⟩ := R.unsigned_slabs μ hL
  choose S hcard hS using h
  obtain ⟨M,hm,h₀,hg⟩ := slice_majorant hC.le
    (show 0 ≤ 4*B by positivity) S hcard
  refine ⟨M,h₀,?_,fun χ σ t n hc ha => ?_⟩
  · have hM (χ) : M χ ≤ ∑' ξ, M ξ := hm.le_tsum χ (fun ξ _ => h₀ ξ)
    refine Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun χ => ?_) (hm.mul_left (2 * ∑' ξ, M ξ))
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hM χ)
      (by norm_num)) (h₀ χ)
  let m := ⌊|t|⌋₊
  refine le_trans ?_ (hg (n,m) χ (hS (n,m) χ σ t rfl hc ha))
  have hn : 1 ≤ 1+(n:ℝ) := by simp
  have hf : (m:ℝ) ≤ |t| := Nat.floor_le (abs_nonneg _)
  have ht : 1+(m:ℝ) ≤ 2*(1+t^2) := by
    nlinarith [sq_nonneg (|t|-1),sq_abs t]
  have h₁ : B/(1+(n:ℝ))^(dK+5) ≤ B/(1+(n:ℝ))^(dK+2) :=
    div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_right₀ hn (by omega))
  refine (div_le_div_of_nonneg_right h₁ (by positivity : 0 ≤ (1+t^2)^2)).trans ?_
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ 1+(m:ℝ)) ht 2
  rw [mul_pow] at h₂
  change _ ≤ 4*B/(1+(n:ℝ))^(dK+2)/(1+(m:ℝ))^2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left h₂ (by positivity)).trans_eq (by ring)

end SarnakK.PrimeTransfer.ArchPeriod
