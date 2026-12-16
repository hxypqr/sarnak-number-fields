module

public import SarnakK.SignBridgeLiftFloors

/-!
# Explicit adaptive deletion budget at every number of rounds
-/

@[expose] public section
noncomputable section
namespace SarnakK.SimLift
open scoped BigOperators ComplexConjugate Classical

namespace Pricing
open RobustSet

variable {B D N x y : ℝ} {i j u v : ℤ}

def rate (D : ℝ) := D^(-5000 : ℤ)

variable {C L t ε : ℝ} {n : ℕ}

set_option maxHeartbeats 1200000 in
theorem Floors.round (h : Floors B N C t) (hBD : B ≤ D)
    (hn : Upper D N n 1 0) (hL : Lower D N L 1000000 0)
    (he : Upper D N ε (-1000000) 0) :
    RoundBudget L C ε t (seed B) (rate D) n := by
  have s := hn.scale
  have hσ := h.cap.scale.high_le (-150)
  have he' := he.shrink h.cap.scale hBD (by decide)
  have hd := h.layer.grow s hBD (by decide)
  have hf := h.first.grow s hBD (by decide)
  have hb : Lower D N (seedFloor C (t/2) (seed B)) (-1303) 0 :=
    ⟨s,(h.paths.grow s hBD (by decide)).bound.trans (half_le_self
      ((div_pos_iff_of_pos_right (by norm_num : (0:ℝ) < 2)).mp h.paths.pos).le)⟩
  have hu : Upper D N C 1 0 := s.up h.cap.nonneg (le_trans (by simpa using h.cap.bound) hBD)
  have hx : Upper D N ((n:ℝ)*rate D) (-4999) 0 := hn.mul (s.high _)
  have hw : Upper D N (4*((n:ℝ)*rate D)) (-4998) 0 := (s.num 4).mul hx
  refine ⟨hσ.pos,(s.high (-5000)).nonneg,
    he'.le h.noise (by decide) (by decide),
    ((s.num 8).mul he).le hd (by decide) (by decide),?_,
    hw.le (hd.mul hf) (by decide) (by decide),?_⟩
  · let a := D^(-2500:ℤ)
    have ha : Lower D N a (-2500) 0 := s.high_le _
    have ha' : Upper D N a (-2500) 0 := s.high _
    refine ⟨a,(((s.num 8).mul hu).mul ha').le hd (by decide) (by decide),?_⟩
    have hv := ha.div (s.num 2) (by norm_num)
    have h₁ := hw.le (hd.mul hv) (by decide) (by decide)
    have h₂ := ((s.num 1).div hL).le hv (by decide) (by decide)
    exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ hd.pos.le)).trans_eq (by rw [← mul_add,add_halves])
  exact ((s.num 16).mul (hx.add ((s.num 2).mul (hw.div hd)))).le hb (by decide) (by decide)

theorem Floors.persistent (h : Floors B N C t) :
    1 ≤ layerDegree C (t/2) (seed B) * B^(1000000:ℕ) := by
  have hd := h.layer.weaken (show (-1000000:ℤ) ≤ -1303 by decide)
  have hx := hd.bound
  rw [zpow_zero,mul_one,show (-1000000:ℤ) = -((1000000:ℕ):ℤ) by decide,
    zpow_neg,zpow_natCast] at hx
  exact (div_le_iff₀ (pow_pos hd.scale.pos _)).mp (by rwa [one_div])

end Pricing

end SarnakK.SimLift
