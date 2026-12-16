module

public import SarnakK.EdgeModes

/-!
# Building the graph comparison from spatial coverage and the prime estimate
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
    {V I J : Type} [Fintype I] {A : Finset V} {E : Finset ((↥A × J) × (↥A × J))}
    {Y N C W e : ℝ}

structure FourierCover (I : Type) [Fintype I] (E : Finset ((↥A × J) × (↥A × J)))
    (Y N C W e : ℝ) where
  sep : ∀ x y : G, x ≠ y → ∃ χ : G →ₜ* Circle, χ x ≠ χ y
  embed : J ↪ I
  X : ↥A → G
  P : I → G
  a : I → ℝ
  k : C(G, ℂ)
  v : C(G, ℂ)
  hk : Kernel μ k
  hv : Kernel μ v
  main : (G →ₜ* Circle) → ℝ
  prime : ∀ ξ, ‖∑ i, amp μ v P (fun j => (a j:ℂ)) ξ i‖ ≤ main ξ + e
  bound : Summable (fun ξ => 2 * main ξ ^ 2)
  total : (∑' ξ, 2 * main ξ ^ 2) ≤ C
  energy : (∫ x, ‖k x‖^2 ∂μ) ≤ W
  nonneg : ∀ p, 0 ≤ a p
  separated : ∀ x y, x ≠ y → autocorr μ k (X x) (X y) = 0
  cover : ∀ x y p q, ((x,q),(y,p)) ∈ E →
    Y / N^2 ≤ autocorr μ (blend μ k v) (X x * P (embed p)) (X y * P (embed q)) *
      (a (embed p) * a (embed q))

variable {μ} (D : FourierCover μ I E Y N C W e)
    [MeasurableSpace (G →ₜ* Circle)] [DiscreteMeasurableSpace (G →ₜ* Circle)]

omit [IsProbabilityMeasure μ] [μ.WeaklyRegular] in
theorem FourierCover.control :
    Integrable (fun ξ => 2 * spectrum μ D.k ξ * D.main ξ ^ 2) Measure.count ∧
    (∫ ξ, 2 * spectrum μ D.k ξ * D.main ξ ^ 2 ∂Measure.count) ≤ C := by
  have h (ξ) : spectrum μ D.k ξ ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (coeff_unit μ D.hk.mass ξ)
  have hh (ξ) : 2 * spectrum μ D.k ξ * D.main ξ ^ 2 ≤ 2 * D.main ξ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (h ξ)) (sq_nonneg _)
  exact (count_le D.bound (fun _ => mul_nonneg (mul_nonneg (by norm_num)
    (sq_nonneg _)) (sq_nonneg _)) hh).imp_right (fun ht => ht.trans D.total)

theorem FourierCover.weight (x y : ↥A) (p q : I) :
    pairWeight Measure.count (modes D.X) (amp μ D.v D.P (fun i => (D.a i:ℂ)))
      (spectrum μ D.k) x y p q =
    autocorr μ (blend μ D.k D.v) (D.X x * D.P p) (D.X y * D.P q) * (D.a p * D.a q) := by
  have h := count_sum (weighted_pair μ D.sep D.k D.v D.hk D.hv D.X D.P
    (fun i => (D.a i:ℂ)) x y p q)
  simpa only [Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re,pairWeight] using h

end SarnakK.Frequency
