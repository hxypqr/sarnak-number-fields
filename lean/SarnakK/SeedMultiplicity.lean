module

public import SarnakK.SeedForced

/-!
# Lower multiplicity after mixing over initial divisors

A domination of the image density by W/μ controls the high-count
part. The low-count part is estimated for each divisor separately.
All parameters are finite and the image maps may have fibres.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset
open scoped Classical BigOperators

variable {α X β : Type} [Fintype X] [Nonempty X]
    {S : Finset α} {w : α → ℝ} {H : X → Finset α}

def DominatedImage (B : Finset β) (ρ : β → ℝ) (Z : β → X → X) (W : X → ℝ) (μ : ℝ) : Prop :=
  ∀ g : X → ℝ, (∀ x, 0 ≤ g x) →
    (∑ d ∈ B, ρ d * 𝔼 x, g (Z d x)) ≤ μ⁻¹ * 𝔼 y, W y * g y

set_option maxHeartbeats 1200000 in
theorem HitLaw.low_multiplicity (h : HitLaw S w H) (hw : ∀ i ∈ S, 0 ≤ w i)
    (B : Finset β) (ρ : β → ℝ) (hρ : ∀ d ∈ B, 0 ≤ ρ d) (h1 : ∑ d ∈ B, ρ d = 1)
    (Z : β → X → X) (W : X → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (hD : DominatedImage B ρ Z W μ) {t U : ℝ} (ht : 0 < t) (hU : 0 ≤ U)
    (m j : ℕ) (hf : ∀ d ∈ B, ∃ F ⊆ S, F.card = m ∧
      (j:ℝ) + t ≤ (∑ i ∈ S, w i) - (∑ i ∈ F, w i) ∧
      ∃ σ : X ≃ X, ∀ x, F ∪ H (σ x) ⊆ H (Z d x)) :
    (∑ d ∈ B, ρ d * 𝔼 x, if W (Z d x) < U then (1:ℝ) else 0) ≤
      (∑ i ∈ S, w i) / t^2 +
        μ⁻¹ * (U * (((∑ i ∈ S, w i) / ((m:ℝ)+1)) ^ j * symMass S w m)) := by
  let g (y : X) := if W y < U ∧ m+j ≤ (H y).card then (1:ℝ) else 0
  have hg (y : X) : 0 ≤ g y := by unfold g; split <;> norm_num
  have hh := h.tilted hw m j hU (fun y => W y * g y)
    (fun y hy => by
      by_cases hwy : W y < U
      · simpa [g,hwy,hy] using hwy.le
      · simpa [g,hwy] using hU)
    (fun y hy => by simp [g,not_le.mpr hy])
  have hu := (hD g hg).trans (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hμ.le))
  let L := (∑ i ∈ S, w i) / t^2
  have hd (d : β) (hd : d ∈ B) :
      (𝔼 x, if W (Z d x) < U then (1:ℝ) else 0) ≤ L + 𝔼 x, g (Z d x) := by
    obtain ⟨F,hF,hc,hj,σ,hz⟩ := hf d hd
    have hs := h.few_forced hw hF (Z d) σ hz ht hj
    rw [hc] at hs
    refine le_trans ?_ (add_le_add hs le_rfl)
    rw [← expect_add_distrib]
    refine expect_le_expect fun x _ => ?_
    unfold g
    by_cases h₁ : W (Z d x) < U <;> by_cases h₂ : (H (Z d x)).card < m+j <;>
      simp [h₁,h₂,not_le.mpr,le_of_not_gt]
  refine le_trans (sum_le_sum (fun d hd' => mul_le_mul_of_nonneg_left (hd d hd') (hρ d hd'))) ?_
  simp only [mul_add,sum_add_distrib,← sum_mul,h1,one_mul]
  exact add_le_add le_rfl hu

end SarnakK.Seed
