module

public import SarnakK.CharBridgeKernel
public import SarnakK.TwistComparison

/-!
# The two-point Fourier identity for the labelled graph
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


def autocorr (k : C(G, ℂ)) (x y : G) : ℝ :=
  ∫ t, ‖k (x⁻¹*t)‖ * ‖k (y⁻¹*t)‖ ∂μ

def spectrum (k : C(G, ℂ)) (ξ : (G →ₜ* Circle)) : ℝ := ‖coeff μ k ξ‖^2

variable (sep : ∀ x y : G, x ≠ y → ∃ χ : (G →ₜ* Circle), χ x ≠ χ y)
    (k : C(G, ℂ)) (hk : Kernel μ k)

set_option maxHeartbeats 700000 in
include sep hk in
theorem autocorr_sum (x y : G) (c : ℂ) :
    HasSum (fun ξ : (G →ₜ* Circle) => spectrum μ k ξ * ((ξ x : ℂ) * conj (ξ y : ℂ) * c).re)
      (autocorr μ k x y * c.re) := by
  let f (a : G) : C(G, ℂ) := ⟨fun t => k (a⁻¹*t), by fun_prop⟩
  let v (a : G) := ContinuousMap.toLp 2 μ ℂ (f a)
  have h := (HilbertBasis.mk (wave_orthonormal μ) (wave_total μ sep)).hasSum_inner_mul_inner
    (v x) (v y)
  simp only [HilbertBasis.coe_mk] at h
  have hc (ξ : (G →ₜ* Circle)) :
      inner ℂ (v x) (ContinuousMap.toLp 2 μ ℂ (wave ξ)) *
        inner ℂ (ContinuousMap.toLp 2 μ ℂ (wave ξ)) (v y) =
      (spectrum μ k ξ:ℂ) * ((ξ x:ℂ) * conj (ξ y:ℂ)) := by
    have hf (a : G) : coeff μ (f a) ξ = conj (ξ a:ℂ) * coeff μ k ξ :=
      coeff_translated μ a k ξ
    rw [← inner_conj_symm]
    unfold v
    rw [wave_inner,wave_inner,hf,hf,map_mul,starRingEnd_self_apply,spectrum,
      Complex.ofReal_pow,← Complex.conj_mul']
    ring
  have hv : inner ℂ (v x) (v y) = (autocorr μ k x y:ℂ) := by
    unfold v autocorr
    rw [ContinuousMap.inner_toLp,← integral_complex_ofReal]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    change k (y⁻¹*t) * conj (k (x⁻¹*t)) = ((‖k (x⁻¹*t)‖ * ‖k (y⁻¹*t)‖ : ℝ):ℂ)
    rw [Complex.ofReal_mul,hk.value (y⁻¹*t),hk.value (x⁻¹*t),mul_comm]
    congr 1
    exact (congrArg (starRingEnd ℂ) (hk.value _).symm).trans ((Complex.conj_ofReal _).trans (hk.value _))
  simp only [hc,hv] at h
  simpa only [mul_assoc,Complex.re_ofReal_mul] using Complex.hasSum_re (h.mul_right c)

end SarnakK.Frequency
