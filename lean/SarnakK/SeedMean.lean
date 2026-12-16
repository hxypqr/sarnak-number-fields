module

public import SarnakK.SeedMajorant

/-!
# Integrating the first loss without union bounding over sites

Every translate preserves the same law. The cost of deleting divisors
is the sum of their individual integrals. No independence between sites
or between the cylinder errors and the deletion events is used.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Sampling
open MeasureTheory Filter
open scoped Classical

variable {X I P : Type} [MeasurableSpace X] {μ : Measure X}

theorem sum_measure_preserving (A : Finset I) (S : I → X → X)
    (hS : ∀ i ∈ A, MeasurePreserving (S i) μ μ)
    {g : X → ℝ} (hg : Integrable g μ) :
    Integrable (fun x => ∑ i ∈ A, g (S i x)) μ ∧
    (∫ x, ∑ i ∈ A, g (S i x) ∂μ) = A.card * ∫ x, g x ∂μ := by
  have hi (i : I) (h : i ∈ A) : Integrable (fun x => g (S i x)) μ :=
    (hS i h).integrable_comp_of_integrable hg
  refine ⟨integrable_finsetSum A hi,?_⟩
  rw [integral_finsetSum A hi]
  have he (i : I) (h : i ∈ A) : (∫ x, g (S i x) ∂μ) = ∫ x, g x ∂μ := by
    have ha : AEStronglyMeasurable g (μ.map (S i)) := by
      rw [(hS i h).map_eq]
      exact hg.aestronglyMeasurable
    rw [← integral_map (hS i h).measurable.aemeasurable ha,(hS i h).map_eq]
  rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]

set_option maxHeartbeats 700000 in
theorem integrate_majorant (A : Finset I) (B : Finset P) (S : I → X → X)
    (hS : ∀ i ∈ A, MeasurePreserving (S i) μ μ)
    {g : X → ℝ} (hg : Integrable g μ) (f d : P → X → ℝ)
    (hf : ∀ p ∈ B, Integrable (f p) μ) (hd : ∀ p ∈ B, Integrable (d p) μ)
    {c E : ℝ} (hc : 0 ≤ c) (hE : ∀ p ∈ B, (∫ x, f p x ∂μ) ≤ E)
    (h : ∀ᵐ x ∂μ, g x ≤ c * ∑ i ∈ A, ∑ p ∈ B, (f p (S i x) + d p (S i x))) :
    (∫ x, g x ∂μ) ≤ c * (A.card * (B.card * E + ∑ p ∈ B, ∫ x, d p x ∂μ)) := by
  let w (x : X) := ∑ p ∈ B, (f p x + d p x)
  have hi (p) (hp : p ∈ B) : Integrable (fun x => f p x + d p x) μ :=
    (hf p hp).add (hd p hp)
  have hw : Integrable w μ := integrable_finsetSum _ hi
  obtain ⟨hs,he⟩ := sum_measure_preserving A S hS hw
  refine (integral_mono_ae hg (hs.const_mul c) h).trans ?_
  rw [integral_const_mul,he]
  apply mul_le_mul_of_nonneg_left _ hc
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold w
  rw [integral_finsetSum B hi]
  have hu (p) (hp : p ∈ B) : (∫ x, f p x + d p x ∂μ) ≤ E + ∫ x, d p x ∂μ := by
    rw [integral_add (hf p hp) (hd p hp)]
    exact add_le_add (hE p hp) le_rfl
  exact (Finset.sum_le_sum hu).trans_eq (by
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul])

end SarnakK.Sampling
