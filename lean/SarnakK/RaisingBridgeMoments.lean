module

public import SarnakK.RaisingBridgeEnergy

/-!
# From rounded conditional moments to the raising estimate

The input D is a rounding of A. The upper test C approximates the
conditional average C₀. Only the rounded input occurs in the moment
comparisons. In particular the large push diagonal never multiplies
the rounding error.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

/-- The three moment bounds refer to the off-diagonal sum, the first
moment against the approximant and the mass mark of its square. -/
structure RoundedLift (P : Finset (𝓞 K)) (A C : Test) (e G : ℝ) where
  D : Test
  C₀ : Test
  rounded : (Function.support D).Finite
  auxiliary : (Function.support C₀).Finite
  finite : (Function.support C).Finite
  output : testEnergy C ≤ G ^ 2
  pulls : ∀ p ∈ P, testEnergy (primePull p D) ≤ G ^ 2
  rounding : testEnergy (D - A) ≤ e ^ 2
  roundedPulls : ∀ p ∈ P, testEnergy (primePull p (D - A)) ≤ e ^ 2
  smoothing : testEnergy (C - C₀) ≤ e ^ 2
  pairs : |testEnergy C₀ - offDiagonalEnergy P D| ≤ e
  first : |testCross (averagePush P D) C - testCross C₀ C| ≤ e
  marked : testCross C (orderedMass P 1 * C) ≤ testEnergy C + e

theorem primeWeight_card {P : Finset (𝓞 K)}
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (p : 𝓞 K) (h : p ∈ P) :
    primeWeight P p ≤ 2 / (P.card : ℝ) := by
  have hmass := realMass_pos hne hp
  have hpos (q : 𝓞 K) (hq : q ∈ P) :=
    mul_pos hmass (OrdinaryLaw.mass_pos (prime_sign (hp q hq)).1)
  rw [le_div_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hne) : (0:ℝ) < P.card)]
  calc
    _ = ∑ _q ∈ P, primeWeight P p := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ q ∈ P, 2 * primeWeight P q := by
      refine Finset.sum_le_sum fun q hq => ?_
      rw [primeWeight, primeWeight, ← one_div, ← div_eq_mul_inv,
        div_le_div_iff₀ (hpos p h) (hpos q hq), one_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hsize p h q hq) hmass.le
    _ = _ := by rw [← Finset.mul_sum, primeWeight_sum hne hp, mul_one]

theorem RoundedLift.energy_error {P : Finset (𝓞 K)} {A C : 𝓞 K → ℂ} {e G : ℝ}
    (L : RoundedLift P A C e G)
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (ha : (Function.support A).Finite)
    (he : 0 ≤ e) (hG : 0 ≤ G)
    (hcard : 2 * G ^ 2 ≤ e * (P.card : ℝ)) :
    |testEnergy C - testEnergy (lower P A)| ≤ 4 * e * G + 2 * e ^ 2 + 2 * e := by
  have hdiag := offDiagonal_error hp hi L.rounded hne (primeWeight_card hne hp hsize) L.pulls
  have hsmall : 2 / (P.card : ℝ) * G ^ 2 ≤ e := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr hne) : (0:ℝ) < P.card)).mpr hcard
  have h₁ := testEnergy_stability L.finite L.auxiliary he hG L.output L.smoothing
  have h₂ := energy_lower_of_pull hne hp (finite_test_sub L.D A L.rounded ha) L.roundedPulls
  rw [lower_sub_test] at h₂
  have h₃ := testEnergy_stability (finite_lower P hp L.D L.rounded) (finite_lower P hp A ha)
    he hG (energy_lower_of_pull hne hp L.rounded L.pulls) h₂
  obtain ⟨a,b⟩ := abs_le.mp h₁
  obtain ⟨c,d⟩ := abs_le.mp L.pairs
  obtain ⟨f,g⟩ := abs_le.mp (hdiag.trans hsmall)
  obtain ⟨i,j⟩ := abs_le.mp h₃
  exact abs_le.mpr ⟨by linarith only [a,c,g,i], by linarith only [b,d,f,j]⟩

theorem RoundedLift.first_error {P : Finset (𝓞 K)} {A C : 𝓞 K → ℂ} {e G : ℝ}
    (L : RoundedLift P A C e G)
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (ha : (Function.support A).Finite)
    (he : 0 ≤ e) (he' : e ≤ 1) (hG : 0 ≤ G) :
    |testCross (averagePush P A) C - testEnergy C| ≤ 2 * e * G + 2 * e := by
  have hj := (marked_jensen hne hp C L.finite).trans L.marked
  have hl : testEnergy (lower P C) ≤ (G + 1) ^ 2 := by
    linarith only [hj, L.output, he', hG]
  have h₁ := testCross_cauchy (finite_test_sub L.D A L.rounded ha)
    (finite_lower P hp C L.finite) he (by positivity : 0 ≤ G + 1) L.rounding hl
  rw [testCross_sub_left L.D A (finite_lower P hp C L.finite),
    averaged_adjoint P hp L.D C L.rounded L.finite, averaged_adjoint P hp A C ha L.finite] at h₁
  have h₂ := testCross_cauchy (finite_test_sub C L.C₀ L.finite L.auxiliary)
    L.finite he hG L.smoothing L.output
  rw [testCross_sub_left C L.C₀ L.finite, testCross_self] at h₂
  obtain ⟨a,b⟩ := abs_le.mp h₁
  obtain ⟨c,d⟩ := abs_le.mp L.first
  obtain ⟨f,g⟩ := abs_le.mp h₂
  exact abs_le.mpr ⟨by linarith only [b,c,g], by linarith only [a,d,f]⟩

theorem RoundedLift.raising {P : Finset (𝓞 K)} {A C : 𝓞 K → ℂ} {e G : ℝ}
    (L : RoundedLift P A C e G)
    (hne : P.Nonempty) (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hi : Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑P)
    (hsize : ∀ p ∈ P, ∀ q ∈ P, OrdinaryLaw.mass q ≤ 2 * OrdinaryLaw.mass p)
    (ha : (Function.support A).Finite)
    (he : 0 ≤ e) (he' : e ≤ 1) (hG : 0 ≤ G)
    (hcard : 2 * G ^ 2 ≤ e * (P.card : ℝ)) :
    |testEnergy C - testEnergy (lower P A)| +
    |testCross A (lower P C) - testEnergy (lower P A)| +
    max 0 (testEnergy (lower P C) - testEnergy (lower P A)) ≤
      5 * (4 * e * G + 4 * e) := by
  refine raising_of_marked_moments hne hp A C ha L.finite ?_ ?_ ?_
  · have h := L.energy_error hne hp hi hsize ha he hG hcard
    linarith only [h, mul_le_of_le_one_right he he']
  · have h := L.first_error hne hp ha he he' hG
    linarith only [h, mul_nonneg he hG, he]
  · linarith only [L.marked, mul_nonneg he hG, he]

end SarnakK.PrimeTransfer
