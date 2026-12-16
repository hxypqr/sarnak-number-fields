module

public import SarnakK.CharBridgeParseval

/-! # Finite atomic measures smoothed by translation -/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory Set
open scoped Classical ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

variable {ι : Type*} (S : Finset ι) (p : ι → G) (a : ι → ℂ)

def spread (k : C(G, ℂ)) : C(G, ℂ) :=
  ⟨fun x => ∑ i ∈ S, a i * k ((p i)⁻¹*x), by
    apply continuous_finsetSum
    intro i hi
    exact continuous_const.mul (k.continuous.comp (continuous_const.mul continuous_id))⟩

def symbol (χ : G →ₜ* Circle) : ℂ := ∑ i ∈ S, a i * conj (χ (p i) : ℂ)

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] in
theorem symbol_bound (χ : G →ₜ* Circle) :
    ‖symbol S p a χ‖ ≤ ∑ i ∈ S, ‖a i‖ := by
  refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl ?_)
  intro i hi
  rw [norm_mul,RCLike.norm_conj,Circle.norm_coe,mul_one]

omit [CompactSpace G] [IsProbabilityMeasure μ] in
theorem coeff_translated (y : G) (k : C(G, ℂ)) (χ : G →ₜ* Circle) :
    (∫ x, conj (χ x : ℂ) * k (y⁻¹*x) ∂μ) = conj (χ y : ℂ) * coeff μ k χ := by
  rw [← integral_mul_left_eq_self (μ:=μ)
    (fun x => conj (χ x : ℂ) * k (y⁻¹*x)) y,coeff,← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [map_mul,Circle.coe_mul,inv_mul_cancel_left,mul_assoc]

omit [IsProbabilityMeasure μ] in
theorem coeff_spread (k : C(G, ℂ)) (χ : G →ₜ* Circle) :
    coeff μ (spread S p a k) χ = symbol S p a χ * coeff μ k χ := by
  change (∫ x, conj (χ x : ℂ) * (∑ i ∈ S, a i * k ((p i)⁻¹*x)) ∂μ) = _
  have hi (i : ι) : Integrable (fun x => conj (χ x : ℂ) * (a i * k ((p i)⁻¹*x))) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i),symbol,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp_rw [mul_left_comm _ (a i) _,integral_const_mul,coeff_translated,mul_assoc]

omit [IsProbabilityMeasure μ] in
theorem spread_energy (k : C(G, ℂ))
    (h : ∀ x : G, ∀ i ∈ S, ∀ j ∈ S, k ((p i)⁻¹*x) ≠ 0 → k ((p j)⁻¹*x) ≠ 0 → i = j) :
    (∫ x, ‖spread S p a k x‖ ^ 2 ∂μ) =
      (∑ i ∈ S, ‖a i‖ ^ 2) * (∫ x, ‖k x‖ ^ 2 ∂μ) := by
  have hx (x : G) : ‖spread S p a k x‖ ^ 2 =
      ∑ i ∈ S, ‖a i‖ ^ 2 * ‖k ((p i)⁻¹*x)‖ ^ 2 := by
    change ‖∑ i ∈ S, a i * k ((p i)⁻¹*x)‖ ^ 2 = _
    by_cases ht : ∃ i ∈ S, k ((p i)⁻¹*x) ≠ 0
    · obtain ⟨i,hi,hi'⟩ := ht
      have hz (j : ι) (hj : j ∈ S) (hne : j ≠ i) : k ((p j)⁻¹*x) = 0 :=
        by_contra fun hn => hne (h x j hj i hi hn hi')
      rw [Finset.sum_eq_single_of_mem i hi (fun j hj hne => by rw [hz j hj hne,mul_zero]),
        Finset.sum_eq_single_of_mem i hi (fun j hj hne => by simp [hz j hj hne]),
        norm_mul,mul_pow]
    · push Not at ht
      rw [Finset.sum_eq_zero fun j hj => by rw [ht j hj,mul_zero],
        Finset.sum_eq_zero fun j hj => by simp [ht j hj]]
      simp
  have hi (i : ι) : Integrable (fun x => ‖a i‖ ^ 2 * ‖k ((p i)⁻¹*x)‖ ^ 2) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  simp_rw [hx]
  rw [integral_finsetSum _ (fun i _ => hi i),Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul,integral_mul_left_eq_self (μ:=μ) (fun x => ‖k x‖ ^ 2) ((p i)⁻¹)]

end SarnakK.CompactFourier
