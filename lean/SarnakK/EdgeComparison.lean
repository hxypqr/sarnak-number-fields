module

public import SarnakK.PrimeFrequencies
public import SarnakK.BundleFourier

/-!
# The operator comparison for a graph of labelled positions

The smoothing weight w is bounded by a second weight b whose inverse
transform vanishes at nonzero position differences. The prime sum may
run over a larger family than the labels used by the graph. Its
normalization is included in the amplitudes χ.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Frequency
open MeasureTheory
open scoped BigOperators Classical

variable {Ω V J I : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {A : Finset V} {μ : Measure Ω}

def pairWeight (μ : Measure Ω) (z : Ω → ↥A → ℂ) (χ : Ω → I → ℂ)
    (w : Ω → ℝ) (x y : ↥A) (p q : I) : ℝ :=
  ∫ ξ, w ξ * pairPhase z χ x y p q ξ ∂μ

structure EdgeData (μ : Measure Ω) (I : Type) [Fintype I]
    (E : Finset ((↥A × J) × (↥A × J))) (Y N C W e : ℝ) where
  embed : J ↪ I
  z : Ω → ↥A → ℂ
  χ : Ω → I → ℂ
  w : Ω → ℝ
  b : Ω → ℝ
  main : Ω → ℝ
  meas : ∀ x, Measurable (fun ξ => z ξ x)
  unit : ∀ ξ x, ‖z ξ x‖ = 1
  nonneg : ∀ ξ, 0 ≤ w ξ
  upper : ∀ ξ, w ξ ≤ b ξ
  prime : ∀ ξ, ‖∑ p, χ ξ p‖ ≤ main ξ + e
  pairInt : ∀ x y p q, Integrable (fun ξ => w ξ * pairPhase z χ x y p q ξ) μ
  densityInt : Integrable (primeDensity w χ) μ
  mainInt : Integrable (fun ξ => 2 * w ξ * main ξ ^ 2) μ
  smoothInt : Integrable b μ
  totalMain : (∫ ξ, 2 * w ξ * main ξ ^ 2 ∂μ) ≤ C
  totalSmooth : (∫ ξ, b ξ ∂μ) ≤ W
  separated : ∀ x y, x ≠ y → kernel μ (phase z) b x y = 0
  pairPos : ∀ x y p q, 0 ≤ pairWeight μ z χ w x y p q
  cover : ∀ x y p q, ((x,q),(y,p)) ∈ E →
    Y / N ^ 2 ≤ pairWeight μ z χ w x y (embed p) (embed q)

variable {E : Finset ((↥A × J) × (↥A × J))} {Y N C W e : ℝ}

theorem spectral_entry (D : EdgeData μ I E Y N C W e) (x y : ↥A) :
    Y / N ^ 2 * (Overlap.edgeCount E (fun a => a.1.val) x.val y.val : ℝ) ≤
      kernel μ (phase D.z) (primeDensity D.w D.χ) x y := by
  let F := pairWeight μ D.z D.χ D.w x y
  have h₀ := Overlap.edge_double_sum_injective E x y D.embed D.embed.injective F
    (D.pairPos x y) (D.cover x y)
  exact h₀.trans_eq
    (pair_integral D.z D.χ D.w x y (D.pairInt x y))

theorem edge_comparison (hY : 0 < Y) (D : EdgeData μ I E Y N C W e) :
    ∃ F : V → V → ℝ, (∀ x ∈ A, ∀ y ∈ A, Y / N ^ 2 *
      (Overlap.edgeCount E (fun a => a.1.val) x y : ℝ) ≤ C + F x y) ∧
      (∀ f : ↥A → ℝ, |(1 / Y) * ∑ x, f x * RobustSet.step (1 / Y)
        (fun i j : ↥A => F i.val j.val) f x| ≤
          (1 / Y) * (2 * e ^ 2) * W * ((1 / Y) * ∑ x, f x ^ 2)) := by
  have hd : 0 ≤ 2 * e ^ 2 := by positivity
  have hl (ξ : Ω) : primeDensity D.w D.χ ξ ≤
      2 * D.w ξ * D.main ξ ^ 2 + 2 * e ^ 2 * D.b ξ :=
    (prime_density_bound D.χ D.w D.main D.nonneg D.prime ξ).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (D.upper ξ) hd))
  obtain ⟨G,hg,herr⟩ := character_comparison D.z D.meas D.unit
    (show 0 ≤ 1 / Y by positivity) hd D.densityInt D.mainInt D.smoothInt
    (fun ξ => mul_nonneg (D.nonneg ξ) (sq_nonneg _))
    (fun ξ => mul_nonneg (mul_nonneg (by norm_num) (D.nonneg ξ)) (sq_nonneg _))
    (fun ξ => (D.nonneg ξ).trans (D.upper ξ)) hl D.totalMain D.totalSmooth
    D.separated _ (spectral_entry D)
  let F (x y : V) := if hx : x ∈ A then if hy : y ∈ A then G ⟨x,hx⟩ ⟨y,hy⟩ else 0 else 0
  have he : (fun x y : ↥A => F x.val y.val) = G := by
    funext x y
    simp [F, x.property, y.property]
  refine ⟨F,?_,?_⟩
  · intro x hx y hy
    simpa [F, hx, hy] using hg ⟨x,hx⟩ ⟨y,hy⟩
  · rw [he]
    exact herr

end SarnakK.Frequency
