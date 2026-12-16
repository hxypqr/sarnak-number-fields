module

public import SarnakK.LevelScore

/-!
# Raising and the three competing directions

A family W specifies the admissible tests at each cost and level. The raising
estimate supplies a test C, norm control and membership at the next cost.
The score comparison itself follows from the arithmetic transfer identities.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Amplification
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

def scored (P Q : Finset (𝓞 K)) (W : ℕ → ℕ → Set Test) (t q : ℝ)
    (n j : ℕ) (s : ℝ) : Prop :=
  ∃ A ∈ W n j, (Function.support A).Finite ∧ testEnergy A ≤ 1 ∧
    levelScore P Q t q j A = s

/-- The analytic conditions for one interior test, with no score
or endpoint assumptions. The cost of a rescaling is bounded by 3/q. -/
structure RaiseTest (P : Finset (𝓞 K)) (W : ℕ → Set Test) (j : ℕ)
    (A : Test) (t q : ℝ) where
  C : Test
  finite : (Function.support C).Finite
  ε : ℝ
  nonneg : 0 ≤ ε
  small : 100 * ε ≤ t * q
  approx :
    |testEnergy C - testEnergy (lower P A)| +
    |testCross A (lower P C) - testEnergy (lower P A)| +
    max 0 (testEnergy (lower P C) - testEnergy (lower P A)) ≤ ε ^ 2
  down : ∀ r : ℝ, q / 3 ≤ r → r⁻¹ • lower P A ∈ W (j - 1)
  up : ∀ r : ℝ, q / 3 ≤ r → r⁻¹ • C ∈ W (j + 1)
  difference : ∀ r : ℝ, q / 3 ≤ r → r⁻¹ • (A - t • lower P C) ∈ W j

theorem score_step {P Q : Finset (𝓞 K)}
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    {W : ℕ → ℕ → Set Test} {t q : ℝ} (ht : t ≤ 1 / 8) (hpos : 0 < q)
    {n j : ℕ} (hj : 0 < j) {A : Test} (ha : (Function.support A).Finite)
    (he : testEnergy A ≤ 1) (R : RaiseTest P (W (n + 1)) j A t q) :
    Nonempty (StepData (scored P Q W t q (n + 1)) j (levelScore P Q t q j A)
      t q (ratio t q j)) := by
  have hc := finite_lower P hp R.C R.finite
  have hl := finite_lower P hp A ha
  have hr0 : 0 < q / 3 := by positivity
  refine ⟨{
    v := Real.sqrt (testEnergy (lower P A))
    u := Real.sqrt (testEnergy R.C)
    p := testCross A (lower P R.C)
    k := testEnergy (lower P R.C)
    w := levelScore P Q t q j (lower P R.C)
    ε := R.ε
    hv := Real.sqrt_nonneg _
    he := R.nonneg
    small := R.small
    raising := ?_
    cauchy := (testCross_le A _ ha hc).trans (add_le_add he le_rfl)
    lower := ?_
    upper := ?_
    subtract := ?_
  }⟩
  · rw [Real.sq_sqrt (testEnergy_nonneg _), Real.sq_sqrt (testEnergy_nonneg _)]
    exact R.approx
  · intro r hr hv
    refine ⟨_, R.down r hr, finite_test_scale _ hl _, energy_rescale _ (hr0.trans_le hr) ?_,
      levelScore_lower P Q hp hq hd ht hpos hj A ha r⟩
    exact (Real.sqrt_le_iff.mp hv).2
  · intro r hr hu
    refine ⟨_, R.up r hr, finite_test_scale _ R.finite _, energy_rescale _ (hr0.trans_le hr) ?_,
      levelScore_raise P Q hp hq hd t q hj R.C R.finite r⟩
    exact (Real.sqrt_le_iff.mp hu).2
  · intro r hr hv
    have hf := finite_test_sub A _ ha (finite_test_scale _ hc t)
    refine ⟨_, R.difference r hr, finite_test_scale _ hf _,
      energy_rescale _ (hr0.trans_le hr) ?_, levelScore_sub P Q t q j A _ ha hc r⟩
    rw [testEnergy_sub A _ ha hc t]
    linarith only [he, hv]

end SarnakK.PrimeTransfer
