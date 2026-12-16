module

public import SarnakK.SignBridgeLiftToll
public import SarnakK.RowSignRound

/-!
# Two scales for uniform polynomial losses in simultaneous lifting
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

/-- B bounds all fixed prices and N is the number of primes. -/
structure Scale (B N : ℝ) : Prop where
  large : 1000 ≤ B
  primes : B^(1000000 : ℤ) ≤ N

theorem Scale.base (s : Scale B N) : 1 < B := lt_of_lt_of_le (by norm_num) s.large

theorem Scale.pos (s : Scale B N) : 0 < B := zero_lt_one.trans s.base

theorem Scale.nonempty (s : Scale B N) : 0 < N :=
  (zpow_pos s.pos _).trans_le s.primes

theorem Scale.less (s : Scale B N) (h : 1000 ≤ D) (hle : D ≤ B) : Scale D N :=
  ⟨h,(zpow_le_zpow_left₀ (by decide) (by linarith) hle).trans s.primes⟩

/-- Exponents are kept separate until the final comparison, so that the
seed size and the surviving degree need not use the number of rounds. -/
structure Upper (B N x : ℝ) (i j : ℤ) : Prop where
  scale : Scale B N
  nonneg : 0 ≤ x
  bound : x ≤ B^i*N^j

structure Lower (B N x : ℝ) (i j : ℤ) : Prop where
  scale : Scale B N
  bound : B^i*N^j ≤ x

theorem Lower.pos (h : Lower B N x i j) : 0 < x :=
  (mul_pos (zpow_pos h.scale.pos _) (zpow_pos h.scale.nonempty _)).trans_le h.bound

theorem Scale.compare (s : Scale B N) (hj : j ≤ v) (hi : i ≤ u + 1000000*(v-j)) :
    B^i*N^j ≤ B^u*N^v := by
  have hN := s.nonempty
  have hB := s.pos
  apply le_trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ s.base.le hi)
    (zpow_nonneg hN.le j))
  rw [zpow_add₀ hB.ne',zpow_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hB.le _)
  exact (mul_le_mul_of_nonneg_right (zpow_le_zpow_left₀ (sub_nonneg.mpr hj)
    (zpow_nonneg hB.le _) s.primes) (zpow_nonneg hN.le j)).trans_eq
    (by rw [← zpow_add₀ hN.ne',sub_add_cancel])

theorem Upper.le (h : Upper B N x i j) (g : Lower B N y u v)
    (hj : j ≤ v) (hi : i ≤ u + 1000000*(v-j)) : x ≤ y :=
  h.bound.trans ((h.scale.compare hj hi).trans g.bound)

theorem Upper.lt (h : Upper B N x i j) (g : Lower B N y u v)
    (hj : j ≤ v) (hi : i < u + 1000000*(v-j)) : x < y := by
  have hl : B^i*N^j < B^(i+1)*N^j :=
    mul_lt_mul_of_pos_right (zpow_lt_zpow_right₀ h.scale.base (by omega))
      (zpow_pos h.scale.nonempty _)
  exact h.bound.trans_lt (hl.trans_le ((h.scale.compare hj (by omega)).trans g.bound))

end Pricing

end SarnakK.SimLift
