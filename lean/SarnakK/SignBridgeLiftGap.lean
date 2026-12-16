module

public import SarnakK.SignBridgeLiftSpread

/-!
# The three simultaneous selection thresholds hold on the same scale
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

variable {C t ε : ℝ}

theorem Floors.absorb (h : Floors B N C t) (hBD : B ≤ D)
    (he : Upper D N ε (-1000000) 0) :
    2*C*seed B + ε ≤ firstDegree C (t/2)/2 := by
  have s := h.cap.scale
  have hd := ((s.num 2).mul h.cap).mul (s.high (-150))
  exact (hd.add (he.shrink s hBD (by decide))).le h.first (by decide) (by decide)

theorem Floors.density (h : Floors B N C t) {W J : ℕ} (hw : (W:ℝ) ≤ B) (hj : (J:ℝ) ≤ B) :
    W*J*seed B ≤ (firstDegree C (t/2)/2)^3/32 := by
  have s := h.cap.scale
  have hz := (s.up (Nat.cast_nonneg _) hw).mul (s.up (Nat.cast_nonneg _) hj)
  exact (hz.mul (s.high (-150))).le ((h.first.pow 3).div (s.num 32) (by norm_num))
    (by decide) (by decide)

set_option maxHeartbeats 1100000 in
theorem Floors.gap (h : Floors B N C t) (s : Scale D N) (hBD : B ≤ D) :
    seed B + (6*fraction D + 132*fraction D)/strongRate D +
      (6*fraction D + 132*fraction D)/weakRate D <
      (firstDegree C (t/2)/2)^3/16 - fraction D := by
  have hα := s.high (-15000)
  have ht := ((s.num 6).mul hα).add ((s.num 132).mul hα)
  have hc := (ht.div (s.high_le (-2000))).shrink h.cap.scale hBD (by decide)
  have hd := (ht.div (s.high_le (-14000))).shrink h.cap.scale hBD (by decide)
  have hm := ((h.cap.scale.high (-150)).add hc).add hd
  rw [lt_sub_iff_add_lt]
  exact (hm.add (hα.shrink h.cap.scale hBD (by decide))).lt
    ((h.first.pow 3).div (h.cap.scale.num 16) (by norm_num)) (by decide) (by decide)

end Pricing

end SarnakK.SimLift
