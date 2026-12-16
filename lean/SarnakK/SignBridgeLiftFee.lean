module

public import SarnakK.SignBridgeLiftBounds
public import SarnakK.SignBridgeLiftGap

/-!
# All single-round lifting hypotheses from polynomial scale bounds
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

variable {N W k b d J : ℕ} {C t ε : ℝ}

set_option maxHeartbeats 1700000 in
theorem Floors.toll (h : Floors B N C t) (hBD : B ≤ D) (he : Upper D N ε (-1000000) 0)
    (hW : (W:ℝ) ≤ B) (hk : (k:ℝ) ≤ B) (hj : 0 < J) (hJ : (J:ℝ) ≤ B)
    (hb : (b:ℝ) ≤ B) (hd : (d:ℝ) ≤ B) :
    Toll N W k J b d (seed B) (firstDegree C (t/2)/2) (layerDegree C (t/2) (seed B)/2)
      (seedFloor C (t/2) (seed B)/2) C ε (rate D) := by
  have s := he.scale
  have hi : Inputs D N W k b d :=
    ⟨s.up (Nat.cast_nonneg _) (hW.trans hBD),s.up (Nat.cast_nonneg _) (hk.trans hBD),
      s.up (Nat.cast_nonneg _) (hb.trans hBD),s.up (Nat.cast_nonneg _) (hd.trans hBD)⟩
  obtain ⟨q⟩ := s.sizes
  have hq := hi.bounds q
  have hf := h.first.grow s hBD (by decide)
  have hσ : Lower D N (seed B) (-150) 0 :=
    (h.cap.scale.high_le _).grow s hBD (by decide)
  have hα : Upper D N (fraction D) (-15000) 0 := s.high _
  have ha : Lower D N (fraction D) (-15000) 0 := s.high_le _
  have hle := hα.le (s.low 1) (by decide) (by decide)
  refine ⟨q.r,q.m,q.j,fraction D,fraction D,fraction D,strongRate D,weakRate D,
    s.nonempty,hj,h.cap.nonneg,he.nonneg,hσ.pos.le,h.first.pos,half_pos h.layer.pos,
    h.absorb hBD he,hq.cut,hq.cover,hq.mult,hq.overlap,hq.loss,hα.nonneg,h.density hW hJ,?_,
    (s.high_le (-2000)).pos,(s.high_le (-14000)).pos,h.gap s hBD,?_,h.spread hBD he,
    hα.nonneg,hle,hα.nonneg,hle,hq.pair,hq.small,hq.small,?_,hq.marked⟩
  · exact hi.colours.le (((hf.pow 3).div (s.num 32) (by norm_num)).mul s.whole_le)
      (by decide) (by decide)
  · exact ((s.num 4).mul (s.high (-2000))).lt (h.paths.grow s hBD (by decide))
      (by decide) (by decide)
  exact q.rup.le (((hσ.mul s.whole_le).mul (ha.pow 4)).mul (ha.pow 7))
    (by decide) (by decide)

end Pricing

end SarnakK.SimLift
