module

public import SarnakK.SignBridgeFreeze

/-!
# Power errors and the number of independent directions
-/

@[expose] public section
noncomputable section
namespace SarnakK.DifferenceLaw
open scoped BigOperators ComplexConjugate Classical

def rank (n : ℕ) := 2^n - 1

theorem rank_succ (n : ℕ) : rank (n+1) = rank n + (rank n + 1) := by
  unfold rank
  rw [pow_succ]
  have : 0 < (2:ℕ)^n := by positivity
  omega

def cost : ℕ → ℕ
  | 0 => 0
  | n+1 => 2*n + 1 + cost n + cost n

def loss : ℕ → ℝ
  | 0 => 0
  | n+1 => 2 ^ cost n * (2 ^ cost n + loss n) + loss n

theorem loss_nonneg (n : ℕ) : 0 ≤ loss n := by
  induction n with
  | zero => simp [loss]
  | succ n ih => rw [loss]; positivity

theorem power_error (n : ℕ) {x y ε : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hε : 0 ≤ ε) (h : x ≤ y + ε) :
    x ^ (2^n) ≤ y ^ (2^n) + 2^n * ε := by
  induction n generalizing x y ε with
  | zero => simpa using h
  | succ n ih =>
    rw [pow_succ' (2:ℕ),pow_mul,pow_mul,pow_succ (2:ℝ),mul_assoc]
    by_cases hy : x ≤ y
    · exact le_add_of_le_of_nonneg (pow_le_pow_left₀ (sq_nonneg _)
        (pow_le_pow_left₀ hx hy _) _) (by positivity)
    · have hp := mul_le_mul_of_nonneg_left (show x + y ≤ 2 by linarith)
        (show 0 ≤ x-y by linarith)
      exact ih (sq_nonneg _) (pow_le_one₀ hx hx') (by positivity) (by nlinarith)

variable {G ι : Type} [AddCommGroup G] [Fintype G] [Fintype ι] [Nonempty ι]

theorem block_unit (μ : ι → Law G) (n : ℕ) (L : List (Law G)) {f : G → ℂ}
    (hf : UnitTest f) : 0 ≤ block μ (n+1) L f ∧ block μ (n+1) L f ≤ 1 := by
  unfold block
  simp only [List.replicate_succ,List.cons_append]
  exact ⟨((uniform ι).const (0:ℝ)).symm.le.trans (Law.mono _ fun i => mixed_nonneg _ _ _ hf),
    (Law.mono _ (g := fun _ => (1:ℝ)) fun i =>
      (le_abs_self _).trans (mixed_bound _ hf)).trans_eq (Law.const _ _)⟩

end SarnakK.DifferenceLaw
