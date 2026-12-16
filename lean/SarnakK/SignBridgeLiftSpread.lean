module

public import SarnakK.SignBridgeLiftRound

/-!
# Cost of the weak spreading steps in the explicit deletion budget
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

def weakRate (D : ℝ) := D^(-14000:ℤ)
def strongRate (D : ℝ) := D^(-2000:ℤ)
def fraction (D : ℝ) := D^(-15000:ℤ)

variable {C t ε : ℝ}

set_option maxHeartbeats 1400000 in
theorem Floors.spread (h : Floors B N C t) (hBD : B ≤ D)
    (he : Upper D N ε (-1000000) 0) :
    finalLoss (seed B) (firstDegree C (t/2)/2) (layerDegree C (t/2) (seed B)/2)
      ε (weakRate D) ≤ rate D := by
  have s := he.scale
  have hf := h.first.grow s hBD (by decide)
  have hd := (h.layer.grow s hBD (by decide)).div (s.num 2) (by norm_num)
  have hσ : Upper D N (seed B) 1 0 := s.up (h.cap.scale.high _).nonneg
    (((h.cap.scale.high (-150)).le (h.cap.scale.low 1) (by decide) (by decide)).trans
      s.base.le)
  have hw : Upper D N (weakRate D) (-14000) 0 := s.high _
  have hy := ((s.num 2).mul hw).add (he.mul hσ)
  have hx := hy.div hf
  have h₀ := ((hw.add hx).div hf).add hx
  have h₁ := (hw.add h₀).div hd
  have h₂ := (hw.add h₁).div hd
  have h₃ := (hw.add h₂).div hd
  have h₄ := (hw.add h₃).div hd
  exact (hw.add ((s.num 2).mul h₄)).le (s.high_le (-5000)) (by decide) (by decide)

end Pricing

end SarnakK.SimLift
