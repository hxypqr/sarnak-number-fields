module

public import SarnakK.EdgeDiscrete
public import SarnakK.EdgeParseval

/-!
# Insert a second smoothing multiplier into both prime sums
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

include hk hv in
omit [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
theorem blend_kernel : Kernel μ (blend μ k v) := by
  have h₀ (g : C(G, ℂ)) : coeff μ g 1 = ∫ x, g x ∂μ := by
    unfold coeff
    simp
  refine ⟨by rw [← h₀,coeff_blend,h₀,h₀,hk.one,hv.one,one_mul],?_⟩
  intro x
  have hn : 0 ≤ ∫ y, ‖k y‖ * ‖v (y⁻¹*x)‖ ∂μ :=
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have he : ((∫ y, ‖k y‖ * ‖v (y⁻¹*x)‖ ∂μ : ℝ) : ℂ) = blend μ k v x := by
    rw [← integral_complex_ofReal]
    simp only [Complex.ofReal_mul,hk.value,hv.value]
    rfl
  rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn]

def modes (ξ : G →ₜ* Circle) (x : V) : ℂ := ξ (X x)

def amp (ξ : G →ₜ* Circle) (i : I) : ℂ := coeff μ v ξ * (ξ (P i) : ℂ) * a i

set_option maxHeartbeats 800000 in
include sep hk hv in
theorem weighted_pair (x y : V) (p q : I) :
    HasSum (fun ξ => spectrum μ k ξ * pairPhase (modes X) (amp μ v P a) x y p q ξ)
      (autocorr μ (blend μ k v) (X x * P p) (X y * P q) * (a p * conj (a q)).re) := by
  refine (autocorr_sum μ sep _ (blend_kernel μ k v hk hv)
    (X x * P p) (X y * P q) (a p * conj (a q))).congr_fun ?_
  intro ξ
  have ht :
      modes X ξ x * amp μ v P a ξ p * conj (modes X ξ y * amp μ v P a ξ q) =
      (‖coeff μ v ξ‖^2:ℝ) *
        ((ξ (X x * P p):ℂ) * conj (ξ (X y * P q):ℂ) * (a p * conj (a q))) := by
    simp only [modes,amp,map_mul,Circle.coe_mul,Complex.ofReal_pow,← Complex.conj_mul']
    ring
  rw [pairPhase,ht,Complex.re_ofReal_mul,spectrum,spectrum,coeff_blend,norm_mul,mul_pow]
  simp only [mul_assoc]

end SarnakK.Frequency
