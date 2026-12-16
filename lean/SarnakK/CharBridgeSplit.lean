module

public import SarnakK.CharBridgeProducts
public import SarnakK.CharBridgeSymbol

/-! # Splitting the shifted spectrum at the small-prime radius -/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open NumberField NumberField.mixedEmbedding Set Hecke SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open CompactFourier MeasureTheory

variable {d i u j : ℕ} {A : BallSupply K} {w : ContDiffBump (1 : mixedEmbedding.mixedSpace K)}
  {δ B E Y L : ℝ} {η : MulChar (labelRing K d) ℂ} {P : Finset (𝓞 K)}
  {σ : ↥(normOne K) →ₜ* Circle} {t : ℝ} {F : 𝓞 K → ℂ} {c : LowerCutoff K L}

/-- The normalized prime sum away from characters close to one on a small ball. -/
def PrimeDecay (A : BallSupply K) (w : ContDiffBump (1:V))
    (i u : ℕ) (δ B : ℝ) : Prop :=
  ∀ (d : ℕ), 0 < d → d ≤ 2^i → ∀ η : MulChar (labelRing K d) ℂ,
    ∀ σ : ↥(normOne K) →ₜ* Circle, ∀ t : ℝ,
      NearChar (polarChar σ t) δ 1 →
      ¬ NearChar (polarChar σ t) (8/2^i) (1/4) →
      ‖firstFactor A w u η σ t‖ ≤ B

/-- The signed lower sum only needs estimates for the remaining characters. -/
def SignedDecay (P : Finset (𝓞 K)) (j : ℕ) (c : LowerCutoff K L)
    (i : ℕ) (Y E : ℝ) : Prop :=
  ∀ (d : ℕ), 0 < d → d ≤ 2^i → ∀ η : MulChar (labelRing K d) ℂ,
    ∀ F : 𝓞 K → ℂ, EigenResidue η F → ∀ σ : ↥(normOne K) →ₜ* Circle, ∀ t : ℝ,
      NearChar (polarChar σ t) (8/2^i) (1/4) →
      ‖secondFactor P j F σ t c.W Y‖ ≤ E

namespace ArchPeriod
variable {R : ArchPeriod K} [MeasurableSpace R.Torus] [BorelSpace R.Torus]
    {μ : Measure R.Torus} [IsProbabilityMeasure μ] [μ.IsHaarMeasure] {r M : ℝ}

omit [BorelSpace R.Torus] [IsProbabilityMeasure μ] [μ.IsHaarMeasure] in
theorem Smear.outside (s : R.Smear μ r M)
    (hp : PrimeDecay A w i u δ B) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (hB : 5/4*(8*δ*M*(r⁻¹)^(dK+1)) ≤ B) (hα : NearChar (polarChar σ t) δ (1/2))
    (hm : 0 < smoothMass A w u) (hi : i < u) (hd : 0 < d) (hd' : d ≤ 2^i)
    (η : MulChar (labelRing K d) ℂ) (χ : R.Torus →ₜ* Circle)
    (he : ¬ NearChar (R.shift (polarChar σ t) χ) (8/2^i) (1/4)) :
    ‖symbol (A.T (2^u)) R.point (firstAtom A w u η σ t) χ‖ * ‖CompactFourier.coeff μ s.k χ‖ ≤ B := by
  by_cases hχ : R.Quiet δ χ
  · obtain ⟨v,hv⟩ := polar_decomposition (R.shift (polarChar σ t) χ)
    have hn := R.near_shift hα hχ
    rw [hv] at he hn
    rw [R.symbol_first hv]
    exact (mul_le_of_le_one_right (norm_nonneg _) (coeff_unit μ s.one.mass _)).trans
      (hp _ hd hd' η _ _ hn he)
  exact (mul_le_mul
    ((symbol_bound _ _ _ _).trans (norm_firstAtom_sum A w hm η σ t hi hd hd'))
    (s.tail _ hδ hδ' χ hχ) (norm_nonneg _) (by norm_num)).trans hB

omit [MeasurableSpace R.Torus] [BorelSpace R.Torus] in
theorem inside (hs : SignedDecay P j c i Y E) (hY : 0 < Y)
    (hF : EigenResidue η F) (hd : 0 < d) (hd' : d ≤ 2^i)
    (χ : R.Torus →ₜ* Circle)
    (he : NearChar (R.shift (polarChar σ t) χ) (8/2^i) (1/4)) :
    ‖symbol (annulus K (2*L) Y) R.point (secondAtom P j F σ t c.W Y) χ‖ ≤ E := by
  obtain ⟨v,hv⟩ := polar_decomposition (R.shift (polarChar σ t) χ)
  rw [hv] at he
  rw [R.symbol_second hY hv]
  exact hs _ hd hd' η F hF _ _ he

end ArchPeriod
end SarnakK.PrimeTransfer
