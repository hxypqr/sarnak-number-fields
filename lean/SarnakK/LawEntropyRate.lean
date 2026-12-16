module

public import SarnakK.LawEntropyRetention

/-!
# Simultaneous control of the weight and the alphabet

The majorant M can be fixed before a history is sampled. Keeping it
at least one and charging at least one nat for a dictionary also covers
empty batches and one-word alphabets.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open NumberField
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U}

structure EntropyState.Rate (A : EntropyState e R U) (M g : ℝ) : Prop where
  cap : max 1 A.cap ≤ M
  budget : M * max 1 A.budget ≤ Fintype.card A.V * Real.exp (-g)

variable {M g : ℝ} (h : A.Rate M g)

include h

theorem EntropyState.Rate.one : 1 ≤ M := (le_max_left _ _).trans h.cap

theorem EntropyState.Rate.cap_le : A.cap ≤ M := (le_max_right _ _).trans h.cap

theorem EntropyState.Rate.cost :
    A.cap * A.budget ≤ Fintype.card A.V * Real.exp (-g) :=
  (mul_le_mul_of_nonneg_left (le_max_right 1 A.budget) A.cap_nonneg).trans
    ((mul_le_mul_of_nonneg_right h.cap_le (le_max_of_le_left zero_le_one)).trans h.budget)

theorem EntropyState.Rate.joint :
    max 1 A.cap * max 1 A.budget ≤ Fintype.card A.V * Real.exp (-g) :=
  (mul_le_mul_of_nonneg_right h.cap (le_max_of_le_left zero_le_one)).trans h.budget

theorem EntropyState.Rate.alphabet :
    max 1 A.budget ≤ Fintype.card A.V * Real.exp (-g) :=
  (le_mul_of_one_le_left (le_max_of_le_left zero_le_one) h.one).trans h.budget

theorem EntropyState.Rate.advance {B : EntropyState e R U} {D X T N P : ℝ}
    (hD : 1 ≤ D) (hT : 1 ≤ T) (hN : 0 ≤ N) (hn : N ≤ X) (hp : 0 ≤ P)
    (hsize : Fintype.card A.V * X ≤ D * Fintype.card B.V)
    (hprice : 8 * D * T ≤ Real.exp (g / 10))
    (hpublic : M * T^2 * (1 + P) ≤ Fintype.card B.V * Real.exp (-nextRate g) / 2)
    (hb : B.cap ≤ A.cap * T^2) (hc : B.budget ≤ P + retain g * (N * A.budget)) :
    B.Rate (M * T^2) (nextRate g) := by
  have ht : 0 ≤ T := zero_le_one.trans hT
  have hm : 0 ≤ M := zero_le_one.trans h.one
  have h₁ : 1 ≤ M * T^2 := one_le_mul_of_one_le_of_one_le h.one (one_le_pow₀ hT)
  refine ⟨max_le h₁ (hb.trans (mul_le_mul_of_nonneg_right h.cap_le (sq_nonneg _))),?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans h₁))
    (retention_cost (Nat.cast_nonneg _) (Nat.cast_nonneg _) hN hn ht hD h.budget hsize
      hprice hpublic)
  have hθ : 0 ≤ retain g := (Real.exp_pos _).le
  refine max_le (le_add_of_le_of_nonneg (le_add_of_nonneg_right hp)
    (mul_nonneg hθ (mul_nonneg hN (le_max_of_le_left zero_le_one)))) (hc.trans ?_)
  exact add_le_add (le_add_of_nonneg_left zero_le_one)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) hN) hθ)

end SarnakK.OrdinaryLaw
