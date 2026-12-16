module

public import SarnakK.SignBridgeLiftSizes
public import SarnakK.SignBridgeLiftSpread

/-!
# The integer thresholds satisfy all covering and counting constraints
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

variable {N W k b d : ℕ}

structure Inputs (D : ℝ) (N W k b d : ℕ) : Prop where
  near : Upper D N W 1 0
  threshold : Upper D N k 1 0
  marked : Upper D N b 1 0
  colours : Upper D N d 1 0

structure Bounds (N W k b d : ℕ) (D : ℝ) (q : Sizes D N) : Prop where
  cut : k ≤ q.r
  cover : 2*(N*W)*k ≤ q.r^2
  mult : 2*(N*W)^2 ≤ q.m*q.r^2
  overlap : 2*(q.m*k) ≤ q.r
  loss : LossBounds N W k q.m q.r q.j b d (fraction D)
  pair : 2*k ≤ q.j
  small : (q.j:ℝ) ≤ 2*fraction D*q.r
  marked : 2*((b+1)*(d*W)) < q.r

set_option maxHeartbeats 1200000 in
theorem Inputs.bounds (h : Inputs D N W k b d) (q : Sizes D N) :
    Bounds N W k b d D q := by
  have s := h.near.scale
  have h₂ := s.num 2
  have hp := s.whole.mul h.near
  have hu := s.high_le (-15000)
  refine ⟨Nat.cast_le.mp (h.threshold.le q.rlow (by decide) (by decide)),?_,?_,?_,
    ⟨Nat.cast_pos.mp q.rlow.pos,Nat.cast_pos.mp q.jlow.pos,?_,?_,?_,?_⟩,?_,?_,?_⟩
  · exact_mod_cast ((h₂.mul hp).mul h.threshold).le (q.rlow.pow 2) (by decide) (by decide)
  · exact_mod_cast (h₂.mul (hp.pow 2)).le (q.mlow.mul (q.rlow.pow 2)) (by decide) (by decide)
  · exact_mod_cast (h₂.mul (q.mup.mul h.threshold)).le q.rlow (by decide) (by decide)
  · exact Nat.cast_le.mp (q.jup.le s.whole_le (by decide) (by decide))
  · exact (h₂.mul (q.mup.mul h.threshold)).le (hu.mul q.rlow) (by decide) (by decide)
  · exact (h.marked.mul h.colours).le (hu.mul s.whole_le) (by decide) (by decide)
  · have h₁ := ((s.num 132).mul s.whole).mul ((h.near.add (s.num 1)).pow 2)
    exact (h₁.mul h.threshold).le (hu.mul (q.jlow.pow 2)) (by decide) (by decide)
  · exact_mod_cast (h₂.mul h.threshold).le q.jlow (by decide) (by decide)
  · exact q.jup.le (((s.low 2).mul hu).mul q.rlow) (by decide) (by decide)
  have hv := (h.marked.add (s.num 1)).mul (h.colours.mul h.near)
  exact_mod_cast (h₂.mul hv).lt q.rlow (by decide) (by decide)

end Pricing

end SarnakK.SimLift
