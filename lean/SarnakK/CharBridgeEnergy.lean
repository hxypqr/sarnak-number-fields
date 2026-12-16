module

public import SarnakK.CharBridgeBlend

/-! # Energy after a second smoothing and a finite exceptional spectrum -/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory Set
open scoped Classical ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

variable [SecondCountableTopology G] [T2Space G] [μ.WeaklyRegular]

omit [SecondCountableTopology G] in
theorem spectral_bound (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (f g : C(G, ℂ)) (B E : ℝ) (T : Finset (G →ₜ* Circle))
    (hs : ∀ χ ∈ T, ‖coeff μ f χ‖ ≤ E)
    (ht : ∀ χ ∉ T, ‖coeff μ f χ‖ ≤ B * ‖coeff μ g χ‖) :
    (∫ x, ‖f x‖^2 ∂μ) ≤ B^2 * (∫ x, ‖g x‖^2 ∂μ) + T.card * E^2 := by
  let r (χ : G →ₜ* Circle) := if χ ∈ T then E^2 else 0
  have hr : HasSum r ((T.card:ℝ)*E^2) := by
    have h : HasSum r (∑ χ ∈ T, r χ) :=
      hasSum_sum_of_ne_finset_zero (fun χ hχ => ite_eq_right hχ)
    simpa [r] using h
  refine hasSum_le (fun χ => ?_) (parseval μ sep f)
    (((parseval μ sep g).mul_left (B^2)).add hr)
  by_cases hχ : χ ∈ T
  · rw [show r χ = E^2 from ite_eq_left hχ]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hs _ hχ) 2).trans
      (le_add_of_nonneg_left (by positivity))
  · rw [show r χ = 0 from ite_eq_right hχ,add_zero,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (ht _ hχ) 2

variable {ι ρ : Type*} (S : Finset ι) (p : ι → G) (a : ι → ℂ)
  (T : Finset ρ) (q : ρ → G) (b : ρ → ℂ)

def doubleSpread (k : C(G, ℂ)) : C(G, ℂ) :=
  spread (S ×ˢ T) (fun i => p i.1 * q i.2) (fun i => a i.1 * b i.2) (blend μ k k)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] in
theorem symbol_product (χ : G →ₜ* Circle) :
    symbol (S ×ˢ T) (fun i => p i.1 * q i.2) (fun i => a i.1 * b i.2) χ =
      symbol S p a χ * symbol T q b χ := by
  rw [symbol,symbol,symbol,Finset.sum_product,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [map_mul,Circle.coe_mul]
  ring

omit [μ.WeaklyRegular] [IsProbabilityMeasure μ] in
theorem coeff_doubleSpread (k : C(G, ℂ)) (χ : G →ₜ* Circle) :
    coeff μ (doubleSpread μ S p a T q b k) χ =
      symbol T q b χ * coeff μ k χ * coeff μ (spread S p a k) χ := by
  rw [doubleSpread,coeff_spread,symbol_product,coeff_blend,coeff_spread]
  ring

theorem energy_doubleSpread
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (k : C(G, ℂ)) (hk : (∫ x, ‖k x‖ ∂μ) = 1)
    (hd : ∀ x : G, ∀ i ∈ S, ∀ j ∈ S, k ((p i)⁻¹*x) ≠ 0 → k ((p j)⁻¹*x) ≠ 0 → i = j)
    (B E : ℝ) (U : Finset (G →ₜ* Circle))
    (hs : ∀ χ ∈ U, ‖symbol S p a χ‖ ≤ E)
    (ht : ∀ χ ∉ U, ‖symbol T q b χ‖ * ‖coeff μ k χ‖ ≤ B) :
    (∫ x, ‖doubleSpread μ S p a T q b k x‖^2 ∂μ) ≤
      B^2 * ((∑ i ∈ S, ‖a i‖^2) * (∫ x, ‖k x‖^2 ∂μ)) +
        U.card * ((∑ i ∈ T, ‖b i‖) * E)^2 := by
  rw [← spread_energy μ S p a k hd]
  refine spectral_bound μ sep _ _ _ _ U ?_ ?_
  · intro χ hχ
    rw [coeff_doubleSpread,coeff_spread]
    simp only [norm_mul]
    have hc := coeff_unit μ hk χ
    exact mul_le_mul
      ((mul_le_of_le_one_right (norm_nonneg _) hc).trans (symbol_bound _ _ _ _))
      ((mul_le_of_le_one_right (norm_nonneg _) hc).trans (hs _ hχ))
      (by positivity) (by positivity)
  · intro χ hχ
    rw [coeff_doubleSpread,norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (ht _ hχ) (norm_nonneg _)

end SarnakK.CompactFourier
