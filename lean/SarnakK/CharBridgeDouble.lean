module

public import SarnakK.CharBridgeTest
public import SarnakK.CharBridgeEnergy

/-! # A two-stage smoothing bound for discrete product sums -/

@[expose] public section
noncomputable section
namespace SarnakK.CompactFourier
open MeasureTheory Set
open scoped Classical ComplexConjugate

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

variable [SecondCountableTopology G] [T2Space G] [μ.WeaklyRegular]
variable {ι ρ : Type*} (S : Finset ι) (p : ι → G) (a : ι → ℂ)
  (T : Finset ρ) (q : ρ → G) (b : ρ → ℂ)

def Close (k : C(G, ℂ)) (s t : G) : Prop :=
  ∃ y z v w : G, k y ≠ 0 ∧ k z ≠ 0 ∧ k v ≠ 0 ∧ k w ≠ 0 ∧ s*(y*z) = t*(v*w)

omit [μ.WeaklyRegular] [IsProbabilityMeasure μ] in
theorem close_of_overlap {k : C(G, ℂ)} {i j : ι}
    (h : Overlap p (blend μ k k) i j) : Close k (p i) (p j) := by
  obtain ⟨x,hi,hj⟩ := h
  obtain ⟨y,z,hy,hz,h₁⟩ := blend_witness hi
  obtain ⟨v,w,hv,hw,h₂⟩ := blend_witness hj
  exact ⟨y,z,v,w,hy,hz,hv,hw,by rw [h₁,h₂,mul_inv_cancel_left,mul_inv_cancel_left]⟩

set_option maxHeartbeats 1200000 in
theorem double_test
    (sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y)
    (k : C(G, ℂ)) (hk : Kernel μ k)
    (hd : ∀ x : G, ∀ i ∈ S, ∀ j ∈ S, k ((p i)⁻¹*x) ≠ 0 → k ((p j)⁻¹*x) ≠ 0 → i = j)
    (B E : ℝ) (U : Finset (G →ₜ* Circle))
    (hs : ∀ χ ∈ U, ‖symbol S p a χ‖ ≤ E)
    (ht : ∀ χ ∉ U, ‖symbol T q b χ‖ * ‖coeff μ k χ‖ ≤ B)
    (Z : ι → ρ → ℂ) (e : ι → ρ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hZ : ∀ i ∈ S, ∀ j ∈ T, ‖Z i j‖ ≤ M)
    (he : ∀ i ∈ S, ∀ j ∈ T, ∀ l ∈ S, ∀ m ∈ T,
      Close k (p i * q j) (p l * q m) → ‖Z i j - Z l m‖ ≤ e i j) :
    ‖∑ i ∈ S, a i * ∑ j ∈ T, b j * Z i j‖ ≤ M * Real.sqrt
      (B^2 * ((∑ i ∈ S, ‖a i‖^2) * (∫ x, ‖k x‖^2 ∂μ)) +
        U.card * ((∑ j ∈ T, ‖b j‖) * E)^2) +
      ∑ i ∈ S, ∑ j ∈ T, ‖a i‖ * ‖b j‖ * e i j := by
  have hc := energy_doubleSpread μ S p a T q b sep k hk.mass hd B E U hs ht
  have hf := test_bound μ (S ×ˢ T) (fun i => p i.1 * q i.2)
    (fun i => a i.1 * b i.2) hk.blend_self (fun i => Z i.1 i.2) (fun i => e i.1 i.2) hM
    (fun i hi => hZ _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2)
    (fun i hi j hj h => he _ (Finset.mem_product.mp hi).1 _ (Finset.mem_product.mp hi).2
      _ (Finset.mem_product.mp hj).1 _ (Finset.mem_product.mp hj).2
      (close_of_overlap μ _ h))
  rw [Finset.sum_product,Finset.sum_product] at hf
  simp only [norm_mul,mul_assoc] at hf
  simp only [Finset.mul_sum,mul_assoc]
  exact hf.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hc) hM) le_rfl)

end SarnakK.CompactFourier
