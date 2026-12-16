module

public import SarnakK.SignBridgeLiftPrices

/-!
# Integer cover and transport thresholds on the polynomial scale
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

theorem rounded (h : Upper B N x i j) (g : Lower B N x i j)
    (hi : 0 ≤ j) (hj : 0 ≤ i + 1000000*j) :
    ∃ n : ℕ, Lower B N n i j ∧ Upper B N n (i+1) j := by
  have h₀ : 1 ≤ x := by
    simpa using (h.scale.compare (j := 0) (i := 0) hi
      (by simpa only [sub_zero] using hj)).trans g.bound
  have ht : (⌈x⌉₊:ℝ) ≤ 2*x := by
    linarith only [Nat.ceil_lt_add_one h.nonneg,h₀]
  refine ⟨⌈x⌉₊,⟨h.scale,g.bound.trans (Nat.le_ceil x)⟩,
    h.scale,Nat.cast_nonneg _,ht.trans ?_⟩
  rw [zpow_add₀ h.scale.pos.ne',zpow_one,mul_comm (B^i) B,mul_assoc]
  exact mul_le_mul ((by norm_num : (2:ℝ) ≤ 1000).trans h.scale.large) h.bound
    h.nonneg h.scale.pos.le

structure Sizes (D N : ℝ) where
  r : ℕ
  j : ℕ
  m : ℕ
  rlow : Lower D N r (-166000) 1
  rup : Upper D N r (-165999) 1
  jlow : Lower D N j (-181100) 1
  jup : Upper D N j (-181099) 1
  mlow : Lower D N m 332100 0
  mup : Upper D N m 332101 0

theorem Scale.sizes (s : Scale D N) : Nonempty (Sizes D N) := by
  obtain ⟨r,hr,hr'⟩ := rounded ((s.high (-166000)).mul s.whole)
    ((s.high_le (-166000)).mul s.whole_le) (by decide) (by decide)
  obtain ⟨j,hj,hj'⟩ := rounded ((s.high (-181100)).mul s.whole)
    ((s.high_le (-181100)).mul s.whole_le) (by decide) (by decide)
  obtain ⟨m,hm,hm'⟩ := rounded (s.high 332100) (s.high_le 332100) (by decide) (by decide)
  exact ⟨r,j,m,hr,hr',hj,hj',hm,hm'⟩

end Pricing

end SarnakK.SimLift
