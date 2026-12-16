module

public import SarnakK.CharBridgeNormGrowth

/-! # A quadratic conductor bound from the cited strip and functional equations -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K


/-- The constants in the preliminary quadratic growth condition have disappeared.
The same exponent two works for every finite modulus and infinity type. -/
theorem NonNormEquation.quadratic (h : NonNormEquation K)
    (r : RademacherBound K) (H : Hypothesis K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {b : ℕ}, 0 < b →
      ∀ φ : V → ℂ, Angular φ → ∀ M : ℝ, 1 ≤ M → ArchHeight φ M →
      ∀ χ : HeckeCharacter K, MatchesRay b φ χ → ∀ D : Regularized χ,
      ∀ s : ℂ, s.re ∈ Icc (7/8) (25/8) →
        ‖D.F s‖ ≤ C * (conductorBound K b M s)^2 := by
  obtain ⟨A,hA,ha⟩ := right_bound H
  obtain ⟨Z,hZ⟩ := zeta_numerator H
  let B := A * (discrBase K)^2 * 12^(2*dK)
  refine ⟨max (normCost K A Z) B, (hA.trans (le_max_left _ _)).trans (le_max_left _ _),?_⟩
  intro b hb φ hφ M hm hM χ hr D s hs
  by_cases ht : ∃ t : ℝ, IdelicPower χ t
  · obtain ⟨_,ht⟩ := ht
    exact (r.norm_polynomial hA ha hZ hb hm hM hr D ht hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  exact (h.polynomial hA ha hb hφ hm hM hr D (not_exists.mp ht) hs).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

theorem NonNormEquation.conductor (h : NonNormEquation K)
    (r : RademacherBound K) (H : Hypothesis K) : ConductorEstimate K := by
  obtain ⟨C,hC,h⟩ := h.quadratic r H
  exact ⟨C,zero_le_one.trans hC,2,h⟩

end SarnakK.Hecke