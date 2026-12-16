module

public import SarnakK.RowSignZero
public import SarnakK.TowerCosts

/-!
# Balancing the model error, collisions and the rational directions
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.Short
open scoped BigOperators ComplexConjugate Classical

open NumberField PrimeTransfer Hecke Filter Topology

def amplification (d s : ℕ) : ℝ := ((6:ℝ)^d)^(2^s : ℕ)

theorem amplification_pos (d s : ℕ) : 0 < amplification d s := by
  unfold amplification
  positivity

theorem force_norm {W M U H ε E a b : ℝ} {J l q : ℕ}
    (hW : 0 < W) (hH : 0 ≤ H) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hJ : 0 < J) (hq : 0 < q) (he : ε = (4*W)⁻¹)
    (h₁ : 1 ≤ W*a) (h₂ : a ≤ ε + H*b + M) (h₃ : M ≤ ε)
    (h₄ : b ≤ E * (U^q + (l:ℝ)/J)) (h₅ : H*E*(1+l) ≤ ε*J) :
    (J:ℝ)⁻¹ ≤ U := by
  by_contra! h
  have hp : 1 ≤ (J:ℝ) := by exact_mod_cast hJ
  have ht := (pow_le_of_le_one hU (h.le.trans (inv_le_one_of_one_le₀ hp)) hq.ne').trans h.le
  have hh : H*b ≤ ε := by
    refine (mul_le_mul_of_nonneg_left h₄ hH).trans ?_
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (add_le_add_left ht _) (mul_nonneg hH hE)).trans ?_
    rw [← one_div,← add_div,← mul_div_assoc,div_le_iff₀ (by positivity)]
    exact h₅
  have hh' : 1 ≤ W * (3 * ε) :=
    h₁.trans (mul_le_mul_of_nonneg_left (by linarith) hW.le)
  rw [he,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)] at hh'
  linarith

theorem threshold_choice {x y : ℕ → ℝ} (hx : RealTowerBound x)
    (hy : RealTowerBound (fun n => (y n)⁻¹)) (hx' : ∀ n, 0 < x n) (hy' : ∀ n, 0 < y n) :
    ∃ k : ℕ → ℕ, TowerBound k ∧ (∀ n, 0 < k n) ∧ ∀ n, x n ≤ y n * k n := by
  have ht := hx.div hy (fun n => (hy' n).le)
  refine ⟨_,ht.ceil,fun n => Nat.ceil_pos.mpr (div_pos (hx' n) (hy' n)),?_⟩
  intro n
  exact (div_le_iff₀' (hy' n)).mp (Nat.le_ceil _)

theorem crossing_threshold (d l : ℕ) {ε H : ℕ → ℝ}
    (he : RealTowerBound (fun n => (ε n)⁻¹)) (hH : RealTowerBound H)
    (he' : ∀ n, 0 < ε n) (hH' : ∀ n, 0 < H n) :
    ∃ J : ℕ → ℕ, TowerBound J ∧ (∀ n, 0 < J n) ∧
      ∀ n, H n * amplification d l * (1+l) ≤ ε n * J n := by
  have h := amplification_pos d l
  refine threshold_choice (RealTowerBound.mul
    (hH.mul (.const _) (fun _ => h.le)) (.const _) (fun _ => ?_)) he ?_ he'
  · positivity
  · intro n; exact mul_pos (mul_pos (hH' n) h) (by positivity)

end SarnakK.PrimeTransfer.MarkWave.Short
