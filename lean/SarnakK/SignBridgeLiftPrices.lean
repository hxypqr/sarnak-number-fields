module

public import SarnakK.SignBridgeLiftArithmetic

/-!
# Elementary scale bounds for lifting parameters
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

theorem Scale.up (s : Scale B N) (h : 0 ≤ x) (hx : x ≤ B) : Upper B N x 1 0 :=
  ⟨s,h,by simpa using hx⟩

theorem Scale.num (s : Scale B N) (x : ℝ) (h : 0 ≤ x := by norm_num)
    (hx : x ≤ 1000 := by norm_num) : Upper B N x 1 0 := s.up h (hx.trans s.large)

theorem Scale.low (s : Scale B N) (x : ℝ) (h : 1 ≤ x := by norm_num) :
    Lower B N x 0 0 := ⟨s,by simpa using h⟩

theorem Scale.whole (s : Scale B N) : Upper B N N 0 1 :=
  ⟨s,s.nonempty.le,by simp⟩

theorem Scale.whole_le (s : Scale B N) : Lower B N N 0 1 := ⟨s,by simp⟩

theorem Scale.high (s : Scale B N) (i : ℤ) : Upper B N (B^i) i 0 :=
  ⟨s,(zpow_pos s.pos _).le,by simp⟩

theorem Scale.high_le (s : Scale B N) (i : ℤ) : Lower B N (B^i) i 0 := ⟨s,by simp⟩

theorem Scale.inverted (s : Scale B N) (hx : 0 < x) (h : x⁻¹ ≤ B) :
    Lower B N x (-1) 0 := by
  refine ⟨s,?_⟩
  rw [zpow_zero,mul_one,zpow_neg_one]
  exact (inv_le_comm₀ s.pos hx).mpr h

theorem Upper.weaken (h : Upper B N x i j) (hi : i ≤ u) : Upper B N x u j :=
  ⟨h.scale,h.nonneg,h.bound.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ h.scale.base.le hi) (zpow_nonneg h.scale.nonempty.le _))⟩

theorem Lower.weaken (h : Lower B N x i j) (hi : u ≤ i) : Lower B N x u j :=
  ⟨h.scale,(mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ h.scale.base.le hi) (zpow_nonneg h.scale.nonempty.le _)).trans h.bound⟩

theorem Upper.shrink (h : Upper B N x i j) (hs : Scale D N) (hd : D ≤ B)
    (hi : i ≤ 0) : Upper D N x i j := by
  refine ⟨hs,h.nonneg,h.bound.trans (mul_le_mul_of_nonneg_right ?_
    (zpow_nonneg hs.nonempty.le _))⟩
  rw [← neg_neg i,zpow_neg B (-i),zpow_neg D (-i)]
  exact (inv_le_inv₀ (zpow_pos h.scale.pos _) (zpow_pos hs.pos _)).mpr
    (zpow_le_zpow_left₀ (neg_nonneg.mpr hi) hs.pos.le hd)

theorem Lower.grow (h : Lower B N x i j) (hs : Scale D N) (hd : B ≤ D)
    (hi : i ≤ 0) : Lower D N x i j := by
  refine ⟨hs,le_trans (mul_le_mul_of_nonneg_right ?_ (zpow_nonneg hs.nonempty.le _)) h.bound⟩
  rw [← neg_neg i,zpow_neg B (-i),zpow_neg D (-i)]
  exact (inv_le_inv₀ (zpow_pos hs.pos _) (zpow_pos h.scale.pos _)).mpr
    (zpow_le_zpow_left₀ (neg_nonneg.mpr hi) h.scale.pos.le hd)

end Pricing

end SarnakK.SimLift
