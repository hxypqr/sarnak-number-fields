module

public import SarnakK.SignBridgeFlatNear

/-!
# Uniform thresholds for all derivative levels
-/

@[expose] public section
noncomputable section
namespace SarnakK.Flatten
open scoped BigOperators ComplexConjugate Classical

open Frequency RobustSet Overlap MeasureTheory

def cap (ι κ : Type) [Fintype ι] [Fintype κ] (d : ℕ) :=
  (5:ℝ)^(Fintype.card κ * (Fintype.card ι + 1)^d)

def retain (C L m ρ : ℝ) := min ρ (ρ^2/(8*C*(m*L)^2))

def density (C L m ρ : ℝ) : ℕ → ℝ
  | 0 => ρ
  | n+1 => density C L m (retain C L m ρ) n

def nextBound (ι : Type) [Fintype ι] (K S M : ℝ) :=
  3 * width ι K M + S * width ι K (3 * width ι K M)

def totalBound (ι : Type) [Fintype ι] (K S M : ℝ) : ℕ → ℝ
  | 0 => 3*width ι K M
  | n+1 => totalBound ι K S (nextBound ι K S M) n

variable {ι κ : Type} [Fintype ι] [Fintype κ] {d n : ℕ} {C L K m M S ρ : ℝ}

theorem cap_le (ι κ : Type) [Fintype ι] [Fintype κ] (h : n ≤ d) :
    overlap (Entries κ ι n) ≤ cap ι κ d := by
  unfold overlap cap Entries
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) h)))

theorem retain_pos (hc : 0 < C) (hl : 0 < L) (hm : 0 < m) (hr : 0 < ρ) :
    0 < retain C L m ρ := by unfold retain; positivity

theorem density_le (C L m ρ : ℝ) (n : ℕ) : density C L m ρ n ≤ ρ := by
  induction n generalizing ρ with
  | zero => exact le_rfl
  | succ n ih => exact (ih _).trans (min_le_left _ _)

theorem density_pos (hc : 0 < C) (hl : 0 < L) (hm : 0 < m) (hr : 0 < ρ)
    (n : ℕ) : 0 < density C L m ρ n := by
  induction n generalizing ρ with
  | zero => exact hr
  | succ n ih => exact ih (retain_pos hc hl hm hr)

theorem nextBound_nonneg (ι : Type) [Fintype ι] (hk : 0 ≤ K) (hs : 0 ≤ S)
    (hm : 0 ≤ M) : 0 ≤ nextBound ι K S M := by
  unfold nextBound width
  positivity

end SarnakK.Flatten
