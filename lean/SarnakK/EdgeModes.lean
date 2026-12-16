module

public import SarnakK.EdgeBlend

/-!
# Orthogonality and integrability for all twists of the position and prime modes
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Frequency
open MeasureTheory CompactFourier
open scoped Classical BigOperators ComplexConjugate

variable {G : Type} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [μ.WeaklyRegular]

variable [SecondCountableTopology G]
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (k v : C(G, ℂ)) (hk : Kernel μ k) (hv : Kernel μ v)
    {V I : Type} (X : V → G) (P : I → G) (a : I → ℂ)

variable [MeasurableSpace (G →ₜ* Circle)] [DiscreteMeasurableSpace (G →ₜ* Circle)]

include sep hk in
omit [SecondCountableTopology G] in
theorem modes_orthogonal (x y : V) (h : autocorr μ k (X x) (X y) = 0)
    (b : V → ℂ) :
    kernel Measure.count (phase (fun ξ j => modes X ξ j * b j)) (spectrum μ k) x y = 0 := by
  have h' := autocorr_sum μ sep k hk (X x) (X y) (b x * conj (b y))
  rw [h,zero_mul] at h'
  refine count_sum (h'.congr_fun ?_)
  intro ξ
  simp only [phase,modes,map_mul]
  ring_nf

include sep hv in
omit [SecondCountableTopology G] in
theorem amp_integrable [Fintype I] :
    Integrable (primeDensity (spectrum μ k) (amp μ v P a)) Measure.count := by
  let B := ∑ i, ‖a i‖
  have hn (ξ : G →ₜ* Circle) : ‖∑ i, amp μ v P a ξ i‖ ≤ B := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [amp,norm_mul,norm_mul,Circle.norm_coe,mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (coeff_unit μ hv.mass ξ)
  refine count_int (Summable.of_nonneg_of_le (fun ξ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ?_ ((parseval μ sep k).summable.mul_right (B^2)))
  intro ξ
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hn ξ) 2)
    (sq_nonneg _)

omit [MeasurableSpace (G →ₜ* Circle)] [DiscreteMeasurableSpace (G →ₜ* Circle)]
    [SecondCountableTopology G] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] [μ.WeaklyRegular]
    [T2Space G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
theorem amp_twist {H : Type} [CommGroup H] (g : I → H) (ψ : DualLabels H) :
    twist (amp μ v P a) g ψ = amp μ v P (fun i => a i * ψ (Additive.ofMul (g i))) := by
  funext ξ i
  simp only [twist,amp,mul_assoc]

end SarnakK.Frequency
