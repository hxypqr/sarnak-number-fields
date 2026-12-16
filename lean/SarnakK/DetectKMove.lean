module

public import SarnakK.DetectKSmoothPath

/-! # Polynomial-size smooth and rational paths along a short direction -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
open NumberField Malcev Hecke Lifting Interpolation OrdinaryLaw Periodic Short
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M L d B P r : ℕ} {A : X.CentralData s M}
    {g : 𝓞 K → X.G} {k : X.I → ℤ}


variable {u : 𝓞 K → ℝ}

theorem scalar_regular (hL : 0 < L) (hu : Weyl.Regular e L B u)
    {x y : 𝓞 K} (hx : ‖rawTime e x‖ ≤ L) (hy : ‖rawTime e y‖ ≤ L) :
    |u x-u y| ≤ B*(‖rawTime e x-rawTime e y‖/L) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_comm]
  exact hu x y (hx.trans (by linarith)) (hy.trans (by linarith))

theorem scalar_bound (hL : 0 < L) (hu : Weyl.Regular e L B u) (hz : u 0 = 0)
    {x : 𝓞 K} (hx : PositiveBox e L x) : |u x| ≤ B := by
  have h := scalar_regular hL hu hx.raw (y := 0) (by rw [map_zero,norm_zero]; positivity)
  rw [hz,map_zero,sub_zero,sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hx.raw))

theorem Control.flow_smooth (h : Control A B) {x : X.G} (hx : ShortVector B (X.coord x))
    {m : ℤ} (hm : m ≠ 0) (hL : 0 < L) (hu : Weyl.Regular e L B u) (hz : u 0 = 0) :
    Smooth X L (B^(flowCost s+1)) (fun t => A.flow x (u t/m)) := by
  have hh (t : 𝓞 K) (ht : PositiveBox e L t) : |u t/m| ≤ B :=
    (CentralData.small_quotient hm _).trans (scalar_bound hL hu hz ht)
  constructor
  · intro t ht
    refine (h.flow_pair hx (hh t ht) (hh t ht)).1.trans ?_
    exact Nat.cast_le.mpr (Nat.pow_le_pow_right h.pos (Nat.le_succ _))
  intro t ht v hv
  refine (h.flow_pair hx (hh t ht) (hh v hv)).2.trans ?_
  rw [← sub_div,pow_succ B,Nat.cast_mul,mul_assoc ((B^flowCost s:ℕ):ℝ)]
  exact mul_le_mul_of_nonneg_left
    ((CentralData.small_quotient hm _).trans (scalar_regular hL hu ht.raw hv.raw))
    (Nat.cast_nonneg _)

def moveCost (s : ℕ) := (pointCost s+4)*(flowCost s+1+(speedCost s+s))

theorem move_pos (s : ℕ) : 0 < moveCost s := by unfold moveCost; positivity


namespace Direction

variable {U : Slice A} (D : Direction U k d B)


theorem coord_bound (h : Control A B) : ShortVector (B^(pointCost s+4)) (X.coord D.point) := by
  have hv : ShortVector B (X.lieCoord s D.point) := by
    rw [D.log_point]
    exact ShortVector.integer h.pos D.bounded
  exact (h.inverse hv).mono (Nat.pow_le_pow_right h.pos (Nat.le_add_right _ _))

theorem smooth (h : Control A B) (hL : 0 < L) (hu : Weyl.Regular e L B u) (hz : u 0 = 0) :
    Smooth X L (B^moveCost s) (D.move ∘ u) := by
  have hb : B ≤ B^(pointCost s+4) := Nat.le_self_pow (by omega) _
  have hh := (h.mono hb).flow_smooth (D.coord_bound h) D.active hL
    (hu.mono (Nat.cast_le.mpr hb)) hz
  rw [moveCost,pow_mul]
  exact hh.mono (Nat.pow_le_pow_right (h.pos.trans_le hb) (Nat.le_add_right _ _))

theorem periodic (h : Control A B) (hk : Short.size B k)
    {q : ℕ} (hq : 0 < q) (hq' : q ≤ B) (hu : Weyl.Rational q u) :
    PeriodicPath X (B^moveCost s) (D.move ∘ u) := by
  have hb : B ≤ B^(pointCost s+4) := Nat.le_self_pow (by omega) _
  have hq₁ := pairing_bound h.cardinal hk D.bounded
  have hq₂ : q*(pairing k D.a).natAbs ≤ B^(pointCost s+4) := by
    exact (Nat.mul_le_mul hq' hq₁).trans (by
      rw [show B*(B*(B*B)) = B^4 by ring]
      exact Nat.pow_le_pow_right h.pos (Nat.le_add_left _ _))
  have hh := (h.mono hb).flow_rational (D.coord_bound h) (divide_rational hu D.active)
    (Nat.mul_pos hq (Int.natAbs_pos.mpr D.active)) hq₂
  rw [moveCost,pow_mul]
  exact hh.mono (Nat.pow_le_pow_right (h.pos.trans_le hb) (Nat.le_add_left _ _))

end Direction
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace.Horizontal
