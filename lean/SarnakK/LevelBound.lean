module

public import SarnakK.ScoreStep

/-!
# The arithmetic level-one estimate

The endpoint and interior assumptions are on the original pairings.
The polynomial cost of dividing by the level factors and all changes of
the normalized score are handled by the proof.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Amplification
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

theorem level_one_lt {P Q : Finset (𝓞 K)}
    (hp : ∀ p ∈ P, Prime (Ideal.span {p})) (hq : ∀ q ∈ Q, Prime (Ideal.span {q}))
    (hd : ∀ p ∈ P, ∀ q ∈ Q, Ideal.span {q} ≠ Ideal.span {p})
    {W : ℕ → ℕ → Set Test} {t δ B C : ℝ} {J N : ℕ}
    (ht : 0 < t) (ht' : t ≤ 1/8) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hJ₀ : 1 ≤ J) (hJ : 4 * (J : ℝ) * t ≤ 1) (hN : 1 ≤ (N : ℝ) * δ ^ 5)
    (hB : 1 ≤ B) (hC : 0 ≤ C)
    (hsmall : C * 2 ^ J * δ < (t ^ 2 / (200 * (((2 * J : ℕ) : ℝ) + 1))) ^ (2 * J + 1))
    (bottom : ∀ n ≤ N, ∀ A ∈ W n 0, (Function.support A).Finite →
      testEnergy A ≤ 1 → totalPair P Q 0 A < B)
    (top : ∀ n ≤ N, ∀ A ∈ W n J, (Function.support A).Finite →
      testEnergy A ≤ 1 → totalPair P Q J A < B * (δ ^ 2 / 2) ^ J)
    (interior : ∀ j, 0 < j → j < J → ∀ A ∈ W N j, (Function.support A).Finite →
      testEnergy A ≤ 1 → totalPair P Q j A ≤ C)
    (raise : ∀ n < N, ∀ j, 0 < j → j < J → ∀ A ∈ W n j, (Function.support A).Finite →
      testEnergy A ≤ 1 → Nonempty (RaiseTest P (W (n + 1)) j A t (δ ^ 2)))
    (A : Test) (hw : A ∈ W 0 1) (ha : (Function.support A).Finite)
    (he : testEnergy A ≤ 1) : totalPair P Q 1 A < B * δ ^ 2 := by
  by_contra! h
  let S := levelScore P Q t (δ ^ 2) 1 A
  have hq' := sq_pos_of_pos hδ
  have hs : B ≤ S := by
    unfold S levelScore
    rw [divisor_one]
    exact (le_div_iff₀ hq').mpr h
  let V (n j : ℕ) : Set Test := {F | j ≤ J ∧ F ∈ W n j}
  refine polynomial_obstruction (F := scored P Q V t (δ ^ 2)) (j₀ := 1) (k := 2*J)
    (C := C * 2 ^ J) ht ht' hδ hδ' hJ hN hsmall (hB.trans hs)
    ⟨A, ⟨hJ₀, hw⟩, ha, he, rfl⟩ ?_ ?_ ?_
  · rintro n hn j s ⟨F, ⟨hj, hw'⟩, hf, he', rfl⟩ (rfl | hj')
    · simp only [levelScore, divisor_zero, div_one]
      exact (bottom n hn F hw' hf he').trans_le hs
    · have heq := le_antisymm hj hj'
      subst j
      apply lt_of_lt_of_le _ hs
      apply (div_lt_iff₀ (divisor_pos ht' hq' J)).mpr
      exact (top n hn F hw' hf he').trans_le (mul_le_mul_of_nonneg_left
        (divisor_lower ht ht' hq' hJ le_rfl) (zero_le_one.trans hB))
  · rintro j s hj hj' ⟨F, ⟨_, hw'⟩, hf, he', rfl⟩
    exact score_le ht ht' hδ hδ' hJ hj'.le (interior j hj hj' F hw' hf he') hC
  · rintro n hn j s hj hj' ⟨F, ⟨_, hw'⟩, hf, he', rfl⟩ _
    obtain ⟨R⟩ := raise n hn j hj hj' F hw' hf he'
    apply score_step (W := V) hp hq hd ht' hq' hj hf he'
    exact {
      C := R.C
      finite := R.finite
      ε := R.ε
      nonneg := R.nonneg
      small := R.small
      approx := R.approx
      down := fun r hr => ⟨by omega, R.down r hr⟩
      up := fun r hr => ⟨hj', R.up r hr⟩
      difference := fun r hr => ⟨hj'.le, R.difference r hr⟩
    }

end SarnakK.PrimeTransfer
