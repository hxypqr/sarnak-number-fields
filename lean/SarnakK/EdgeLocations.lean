module

public import SarnakK.EdgePositions
public import SarnakK.EdgeUniform

/-!
# Verification of projection separation and prime coverage for a rich graph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.ArchPeriod
open MeasureTheory NumberField NumberField.mixedEmbedding CompactFourier Frequency Hecke
open scoped Classical BigOperators ComplexConjugate

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

local notation "V" => mixedEmbedding.mixedSpace K

variable (R : ArchPeriod K) [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    (μ : Measure R.Torus) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

open MarkGraph
variable {U P : BallSupply K} {Z : Finset (𝓞 K)}
  {F : ↥Z → 𝓞 K → ℂ} {u H N : ℕ} {E : SimLift.Arcs Z (P.T (2^u))}
  {L X B C θ r A c κ : ℝ}


def edgeScale (d : ℕ) (r κ : ℝ) := (32*r)⁻¹^d/2*κ^2

omit [IsProbabilityMeasure μ] in
theorem rich_test (hL : 0 < L) (hX : 0 < X) (hB : 0 < B)
    (hR : (L*4)^2 < Real.exp R.step)
    (h : Rich Z (P.T (2^u)) E F H (2^u) N L X B C θ)
    (hr : 0 < r) (hr' : r ≤ 1/8) (hs : 6*L*X*r < N*(H:ℝ))
    (hδ : 8*L*(B*H) < c*r*X)
    (s : R.Smear μ r A)
    (hnear : ∀ x y : R.Torus, y⁻¹*x ∈ R.ball (c*r) →
      ((32*r)⁻¹^dK)/2 ≤ autocorr μ (blend μ s.k s.k) x y)
    (hk : 0 < κ) (hsub : P.T (2^u) ⊆ U.T (2^u))
    (hatom : ∀ p ∈ P.T (2^u), κ / (P.T (2^u)).card ≤ edgeAtom U (2^u) p) :
    TestPositions s U (2^u) E (edgeScale dK r κ) := by
  refine ⟨hsub,fun x y hxy => ?_,fun x y p q he => ?_⟩
  · obtain ⟨φ,hφ⟩ := h.apart _ x.property _ y.property (mt Subtype.ext hxy)
    rw [Nat.cast_mul] at hφ
    exact R.disjoint_corr μ hL hX hR hr (by linarith) (h.centre x.property)
      (h.centre y.property) (hs.trans_le (hφ.trans (arch_difference _ _ φ))) s.small
  · have hl := hnear _ _ (R.rich_ratio hL hX hB h hδ he)
    unfold edgeScale
    rw [mul_div_assoc,← div_pow,sq (κ/_)]
    exact mul_le_mul hl (mul_le_mul (hatom _ p.property) (hatom _ q.property)
      (by positivity) (le_trans (by positivity) (hatom _ p.property))) (by positivity)
      (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))

end SarnakK.PrimeTransfer.ArchPeriod
