module

public import SarnakK.CharBridgeKernel

/-! # Removing a smoothing without choosing measurable representatives -/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory Set
open scoped Classical ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

variable {ι : Type*} (S : Finset ι) (p : ι → G) (a : ι → ℂ)

def Overlap (k : C(G, ℂ)) (i j : ι) : Prop :=
  ∃ x, k ((p i)⁻¹*x) ≠ 0 ∧ k ((p j)⁻¹*x) ≠ 0

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
theorem test_pointwise (k : C(G, ℂ))
    (Z : ι → ℂ) (e : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hZ : ∀ i ∈ S, ‖Z i‖ ≤ M)
    (h : ∀ i ∈ S, ∀ j ∈ S, Overlap p k i j → ‖Z i - Z j‖ ≤ e i) (x : G) :
    ‖spread S p (fun i => a i * Z i) k x‖ ≤
      M * ‖spread S p a k x‖ + ∑ i ∈ S, ‖a i‖ * e i * ‖k ((p i)⁻¹*x)‖ := by
  obtain ⟨z,hz,hr⟩ : ∃ z : ℂ, ‖z‖ ≤ M ∧
      ∀ i ∈ S, k ((p i)⁻¹*x) ≠ 0 → ‖Z i - z‖ ≤ e i := by
    by_cases ht : ∃ j ∈ S, k ((p j)⁻¹*x) ≠ 0
    · obtain ⟨j,hj,ht'⟩ := ht
      exact ⟨Z j,hZ j hj,fun i hi hn => h i hi j hj ⟨x,hn,ht'⟩⟩
    · push Not at ht
      exact ⟨0,by simpa using hM,fun i hi hn => False.elim (hn (ht _ hi))⟩
  have hm : spread S p (fun i => a i * Z i) k x = z * spread S p a k x +
      ∑ i ∈ S, a i * (Z i - z) * k ((p i)⁻¹*x) := by
    change (∑ i ∈ S, a i * Z i * k ((p i)⁻¹*x)) = z * (∑ i ∈ S, a i * k ((p i)⁻¹*x)) + _
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans ?_))
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hz (norm_nonneg _)
  · refine Finset.sum_le_sum fun i hi => ?_
    by_cases hn : k ((p i)⁻¹*x) = 0
    · simp [hn]
    rw [norm_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hr i hi hn) (norm_nonneg _)) (norm_nonneg _)

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] [CommGroup G] in
theorem mass_le_sqrt_energy (f : C(G, ℂ)) :
    (∫ x, ‖f x‖ ∂μ) ≤ Real.sqrt (∫ x, ‖f x‖^2 ∂μ) := by
  have h : MemLp (fun x => ‖f x‖) 2 μ :=
    f.continuous.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp
    ((ProbabilityTheory.variance_eq_sub h) ▸ ProbabilityTheory.variance_nonneg _ _ :
      0 ≤ (∫ x, ((fun x => ‖f x‖) ^ 2) x ∂μ) - (∫ x, ‖f x‖ ∂μ)^2))

theorem test_bound {k : C(G, ℂ)} (hk : Kernel μ k)
    (Z : ι → ℂ) (e : ι → ℝ) {M : ℝ} (hM : 0 ≤ M) (hZ : ∀ i ∈ S, ‖Z i‖ ≤ M)
    (h : ∀ i ∈ S, ∀ j ∈ S, Overlap p k i j → ‖Z i - Z j‖ ≤ e i) :
    ‖∑ i ∈ S, a i * Z i‖ ≤
      M * Real.sqrt (∫ x, ‖spread S p a k x‖^2 ∂μ) + ∑ i ∈ S, ‖a i‖ * e i := by
  have hm : (∫ x, spread S p (fun i => a i * Z i) k x ∂μ) = ∑ i ∈ S, a i * Z i := by
    have hi (i : ι) : Integrable (fun x => a i * Z i * k ((p i)⁻¹*x)) μ := by
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      fun_prop
    change (∫ x, ∑ i ∈ S, a i * Z i * k ((p i)⁻¹*x) ∂μ) = _
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul,integral_mul_left_eq_self k,hk.one,mul_one]
  have hi (i : ι) : Integrable (fun x => ‖a i‖ * e i * ‖k ((p i)⁻¹*x)‖) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    fun_prop
  have hj : Integrable (fun x => M * ‖spread S p a k x‖) μ := by
    exact (continuous_const.mul (spread S p a k).continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← hm]
  refine (norm_integral_le_of_norm_le
    (hj.add (integrable_finsetSum _ fun i _ => hi i))
    (Filter.Eventually.of_forall (test_pointwise S p a k Z e hM hZ h))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hj (integrable_finsetSum _ fun i _ => hi i),integral_const_mul,
    integral_finsetSum _ (fun i _ => hi i)]
  refine add_le_add (mul_le_mul_of_nonneg_left (mass_le_sqrt_energy μ _) hM)
    (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [integral_const_mul,integral_mul_left_eq_self (μ:=μ) (fun x => ‖k x‖) ((p i)⁻¹),
    hk.mass,mul_one]

end SarnakK.CompactFourier
