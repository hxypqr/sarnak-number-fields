module

public import SarnakK.LevelBound

/-!
# Interior estimates from the raising inequality

The approximation already controls the norm of each lowered test.
Rescaling by 2 at each step costs at most J further budget increments.
This yields an interior bound without an independent assumption on the
correlations at the final budget.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

theorem RaiseTest.lower_energy {P : Finset (𝓞 K)} {W : ℕ → Set Test}
    {j : ℕ} {A : Test} {t q : ℝ} (R : RaiseTest P W j A t q)
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (ha : (Function.support A).Finite) :
    testEnergy (lower P A) ≤ testEnergy A + 2 * R.ε ^ 2 := by
  have hc := testCross_le A _ ha (finite_lower P hp R.C R.finite)
  have h := R.approx
  have h₁ := abs_nonneg (testEnergy R.C - testEnergy (lower P A))
  have h₂ := neg_le_abs (testCross A (lower P R.C) - testEnergy (lower P A))
  have h₃ := le_max_right (0 : ℝ) (testEnergy (lower P R.C) - testEnergy (lower P A))
  have h₄ := le_max_left (0 : ℝ) (testEnergy (lower P R.C) - testEnergy (lower P A))
  linarith only [hc, h, h₁, h₂, h₃, h₄]

variable {P Q : Finset (𝓞 K)}
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    {W : ℕ → ℕ → Set (𝓞 K → ℂ)} {t δ B : ℝ} {J N : ℕ}

include hp hq hd in
theorem interior_descent (ht : 0 < t) (ht' : t ≤ 1/8) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (bottom : ∀ n ≤ N + J, ∀ A ∈ W n 0, (Function.support A).Finite →
      testEnergy A ≤ 1 → totalPair P Q 0 A < B)
    (step : ∀ n < N + J, ∀ j, 0 < j → j < J → ∀ A ∈ W n j, (Function.support A).Finite →
      testEnergy A ≤ 1 → Nonempty (RaiseTest P (W (n + 1)) j A t (δ ^ 2)))
    (j n : ℕ) (hj : j < J) (hn : n + j ≤ N + J)
    (A : Test) (hw : A ∈ W n j) (ha : (Function.support A).Finite) (he : testEnergy A ≤ 1) :
    totalPair P Q j A < 2 ^ j * B := by
  have hq' : δ ^ 2 ≤ 1 := pow_le_one₀ hδ.le hδ'
  induction j generalizing n A with
  | zero =>
    rw [pow_zero, one_mul]
    exact bottom n (by omega) A hw ha he
  | succ j ih =>
    obtain ⟨R⟩ := step n (by omega) (j+1) (by omega) hj A hw ha he
    have hε : R.ε ≤ 1 := by
      linarith only [R.small, mul_le_of_le_one_right ht.le hq', ht']
    have hl : testEnergy (lower P A) ≤ (2 : ℝ) ^ 2 := by
      linarith only [R.lower_energy hp ha, he, pow_le_one₀ (n := 2) R.nonneg hε]
    have hdwn : (2 : ℝ)⁻¹ • lower P A ∈ W (n+1) j := R.down 2 (by linarith only [hq'])
    have hi := ih (n+1) (by omega) (by omega) _ hdwn
      (finite_test_scale _ (finite_lower P hp A ha) _) (energy_rescale _ (by norm_num) hl)
    rw [totalPair_scale, ← totalPair_lower P Q hp hq hd j A ha] at hi
    rw [pow_succ]
    linarith only [hi]

include hp hq hd in
theorem level_one_of_endpoints
    (ht : 0 < t) (ht' : t ≤ 1/8) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hJ₀ : 1 ≤ J) (hJ : 4 * (J : ℝ) * t ≤ 1) (hN : 1 ≤ (N : ℝ) * δ ^ 5)
    (hB : 1 ≤ B)
    (hsmall : 2 ^ J * B * 2 ^ J * δ <
      (t ^ 2 / (200 * (((2 * J : ℕ) : ℝ) + 1))) ^ (2 * J + 1))
    (bottom : ∀ n ≤ N + J, ∀ A ∈ W n 0, (Function.support A).Finite →
      testEnergy A ≤ 1 → totalPair P Q 0 A < B)
    (top : ∀ n ≤ N, ∀ A ∈ W n J, (Function.support A).Finite →
      testEnergy A ≤ 1 → totalPair P Q J A < B * (δ ^ 2 / 2) ^ J)
    (step : ∀ n < N + J, ∀ j, 0 < j → j < J → ∀ A ∈ W n j, (Function.support A).Finite →
      testEnergy A ≤ 1 → Nonempty (RaiseTest P (W (n + 1)) j A t (δ ^ 2)))
    (A : Test) (hw : A ∈ W 0 1) (ha : (Function.support A).Finite)
    (he : testEnergy A ≤ 1) : totalPair P Q 1 A < B * δ ^ 2 := by
  have hb : 0 ≤ B := zero_le_one.trans hB
  refine level_one_lt (W := W) hp hq hd ht ht' hδ hδ' hJ₀ hJ hN hB (by positivity : 0 ≤ 2 ^ J * B)
    hsmall (fun n hn => bottom n (by omega)) top ?_ (fun n hn => step n (by omega))
    A hw ha he
  intro j _ hj F hw' hf he'
  exact (interior_descent hp hq hd ht ht' hδ hδ' bottom step j N hj (by omega)
    F hw' hf he').le.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj.le) hb)

end SarnakK.PrimeTransfer
