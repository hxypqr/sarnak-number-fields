module

public import SarnakK.SwapSupply
public import SarnakK.SwapMoments

/-!
# Moments on the two windows of an exchange

The left reciprocal mass normalizes both families. Each window has
its own unnormalized mass and its own finite residue projection.
Only the law of that projection is needed.
-/

@[expose] public section
noncomputable section
namespace SarnakK.SwapPairs.Exchange
open MeasureTheory
open scoped NumberField Classical BigOperators

variable {K : Type} [Field K] [NumberField K]
    {T : ℕ → Finset (𝓞 K)} {I E : Finset K} {A R : ℝ}
    (D : Exchange T I E A R)

attribute [local instance] SarnakK.SwapPairs.Exchange.rows

def side (u : Bool) (i : D.Row) : Ideal (𝓞 K) := Ideal.span {D.el i u}

theorem side_nonzero (u : Bool) (i : D.Row) : D.side u i ≠ ⊥ :=
  (D.prime i u).ne_zero

theorem side_coprime (u : Bool) :
    Pairwise (fun i j => IsCoprime (D.side u i) (D.side u j)) := by
  intro i j hij
  exact prime_ideal_coprime (Ideal.isPrime_of_prime (D.prime i u)) (D.side_nonzero u i)
    (Ideal.isPrime_of_prime (D.prime j u)) (D.side_nonzero u j)
    (fun he => hij (D.distinct i j u u he).1)

def leftMass : ℝ := swapMass (D.side false)

theorem mass_le_left : R ≤ D.leftMass := by
  simpa only [leftMass, swapMass, side, norm, one_div] using D.mass

theorem right_le_left : swapMass (D.side true) ≤ D.leftMass := by
  unfold leftMass swapMass
  refine Finset.sum_le_sum fun i _ => ?_
  simpa only [one_div, side, norm] using
    one_div_le_one_div_of_le (D.ratio i).1 (D.ratio i).2.1

variable {L : Ideal (𝓞 K)}

/-- Each row contributes the slice indicator divided by the same mass. -/
def normalized (u : Bool) (h : ∀ i, L ≤ D.side u i) (i : D.Row) (z : 𝓞 K ⧸ L) : ℝ :=
  (if Ideal.Quotient.factor (h i) z = 0 then 1 else 0) / D.leftMass

theorem sum_normalized (u : Bool) (h : ∀ i, L ≤ D.side u i) (z : 𝓞 K ⧸ L) :
    (∑ i, D.normalized u h i z) = swapCount (D.side u) h z / D.leftMass := by
  unfold normalized swapCount
  rw [← Finset.sum_div]
  refine congrArg (fun t : ℝ => t / D.leftMass) (Finset.sum_congr rfl fun i _ => ?_)
  have hi : (Ideal.absNorm (D.side u i) : ℝ) ≠ 0 := by
    exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.mp (D.side_nonzero u i))
  unfold idealMark
  split
  · exact (inv_mul_cancel₀ hi).symm
  · exact (mul_zero _).symm

variable {X : Type} [MeasurableSpace X] [Fintype (𝓞 K ⧸ L)]
    {μ : Measure X} {ℓ : ℝ}

theorem left_variance (hm : 0 < D.leftMass) (h : ∀ i, L ≤ D.side false i)
    (Z : X → 𝓞 K ⧸ L) (hℓ : 0 ≤ ℓ)
    (hμ : ∀ f : 𝓞 K ⧸ L → ℝ, (∫ x, f (Z x) ∂μ) = ℓ * 𝔼 z, f z) :
    (∫ x, ((∑ i, D.normalized false h i (Z x)) - 1) ^ 2 ∂μ) ≤ ℓ / D.leftMass := by
  have hv := swapCount_normalized_variance (D.side false) h
    (D.side_nonzero false) (D.side_coprime false) hm (le_refl D.leftMass)
  change (𝔼 z, (swapCount (D.side false) h z / D.leftMass -
    D.leftMass / D.leftMass)^2) ≤ 1 / D.leftMass at hv
  rw [div_self hm.ne'] at hv
  rw [hμ (fun z => ((∑ i, D.normalized false h i z) - 1) ^ 2)]
  simp only [sum_normalized]
  exact (mul_le_mul_of_nonneg_left hv hℓ).trans_eq (by rw [← mul_div_assoc, mul_one])

theorem right_second (hm : 0 < D.leftMass) (h : ∀ i, L ≤ D.side true i)
    (Z : X → 𝓞 K ⧸ L) (hℓ : 0 ≤ ℓ)
    (hμ : ∀ f : 𝓞 K ⧸ L → ℝ, (∫ x, f (Z x) ∂μ) = ℓ * 𝔼 z, f z) :
    (∫ x, (∑ i, D.normalized true h i (Z x)) ^ 2 ∂μ) ≤ ℓ * (1 + 1 / D.leftMass) := by
  rw [hμ (fun z => (∑ i, D.normalized true h i z) ^ 2)]
  simp only [sum_normalized]
  exact mul_le_mul_of_nonneg_left (swapCount_normalized_second (D.side true) h
    (D.side_nonzero true) (D.side_coprime true) hm D.right_le_left) hℓ

end SarnakK.SwapPairs.Exchange
