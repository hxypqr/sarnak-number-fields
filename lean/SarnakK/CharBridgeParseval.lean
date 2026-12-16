module

public import SarnakK.CompactBessel

/-! # Parseval on a compact abelian group with separating characters -/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory Set
open scoped Classical ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

open Submodule

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
theorem wave_inner (χ : G →ₜ* Circle) (f : C(G, ℂ)) :
    inner ℂ (ContinuousMap.toLp 2 μ ℂ (wave χ)) (ContinuousMap.toLp 2 μ ℂ f) = coeff μ f χ := by
  rw [ContinuousMap.inner_toLp,coeff]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

theorem wave_orthonormal :
    Orthonormal ℂ (fun χ : G →ₜ* Circle => ContinuousMap.toLp 2 μ ℂ (wave χ)) := by
  rw [orthonormal_iff_ite]
  intro χ ψ
  rw [wave_inner,coeff_wave]
  simp only [eq_comm]

variable [T2Space G] [μ.WeaklyRegular]

omit [IsTopologicalGroup G] [μ.IsHaarMeasure] in
theorem wave_total (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y) :
    ⊤ ≤ (span ℂ (range fun χ : G →ₜ* Circle =>
      ContinuousMap.toLp 2 μ ℂ (wave χ))).topologicalClosure := by
  let u := ContinuousMap.toLp (E:=ℂ) 2 μ ℂ
  have hd : (LinearMap.range u.toLinearMap).topologicalClosure = ⊤ := by
    rw [← dense_iff_topologicalClosure_eq_top]
    exact ContinuousMap.toLp_denseRange ℂ μ ℂ (by norm_num : (2:ENNReal) ≠ ⊤)
  have h := topologicalClosure_map u (span ℂ (range (wave (G:=G))))
  rw [dense_waves sep,Submodule.map_top,Submodule.map_span,← Set.range_comp] at h
  exact le_trans (le_of_eq hd.symm) (topologicalClosure_minimal _ h
    (Submodule.isClosed_topologicalClosure _))

set_option maxHeartbeats 800000 in
theorem parseval (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (f : C(G, ℂ)) :
    HasSum (fun χ => ‖coeff μ f χ‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  let u := ContinuousMap.toLp 2 μ ℂ f
  have h := (HilbertBasis.mk (wave_orthonormal μ) (wave_total μ sep)).hasSum_inner_mul_inner u u
  simp only [HilbertBasis.coe_mk] at h
  have h₁ (χ : G →ₜ* Circle) :
      inner ℂ u (ContinuousMap.toLp 2 μ ℂ (wave χ)) *
        inner ℂ (ContinuousMap.toLp 2 μ ℂ (wave χ)) u = ((‖coeff μ f χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm]
    unfold u
    rw [wave_inner,Complex.conj_mul',Complex.ofReal_pow]
  have h₂ : inner ℂ u u = ((∫ x, ‖f x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    unfold u
    rw [ContinuousMap.inner_toLp,← integral_complex_ofReal]
    simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp only [h₁,h₂] at h
  exact Complex.hasSum_ofReal.mp h

end SarnakK.CompactFourier
