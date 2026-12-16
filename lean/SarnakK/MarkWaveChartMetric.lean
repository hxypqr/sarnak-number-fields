module

public import SarnakK.MarkWaveChartScaling
public import SarnakK.MarkWaveScaledSection

/-!
# Induced metric and coordinate comparison for rational subgroups

Dilation of the coordinates never changes the metric. The ambient
and subgroup coordinate charts are locally comparable by the two
polynomial maps.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke
open scoped Classical BigOperators

def chartCost (s b : ℕ) := b + b.factorial*b^s + b*polyCost b s b +
  polyCost b s b * MarkWave.conjugateCost b s b

theorem chartCost_tower {s b : ℕ → ℕ} (hs : TowerBound s) (hb : TowerBound b) :
    TowerBound (fun n => chartCost (s n) (b n)) := by
  have hp := polyCost_tower hb hs hb
  exact ((hb.add ((factorial_bound hb).mul (variable_power hb hs))).add (hb.mul hp)).add
    (hp.mul (conjugate_tower hb hs hb))

theorem chartCost_le (s b : ℕ) : b ≤ chartCost s b := by unfold chartCost; omega

namespace RationalChart

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b : ℕ} {U : Flag e S d k s} (C : RationalChart U b)

@[instance_reducible] def metric : PseudoMetricSpace C.H :=
  PseudoMetricSpace.induced C.ι inferInstance

theorem right_invariant [IsIsometricSMul Gᵐᵒᵖ G] :
    let _ := C.metric
    IsIsometricSMul C.Hᵐᵒᵖ C.H := by
  let _ := C.metric
  refine ⟨fun z => Isometry.of_dist_eq ?_⟩
  intro x y
  change dist (C.ι (x*z.unop)) (C.ι (y*z.unop)) = dist (C.ι x) (C.ι y)
  rw [map_mul,map_mul,dist_mul_right]

local notation "X" => U.space.coord
local notation "P" => polyCost b s b
local notation "D" => chartCost s b

theorem forward_norm (h : U.Arithmetic) (x : C.H) (hx : ‖C.Y x‖ ≤ 1) :
    ‖X (C.ι x)‖ ≤ (P:ℝ) * ‖C.Y x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (P:ℝ)*‖C.Y x‖)).mpr
  intro i
  obtain ⟨p,hp,_,he⟩ := C.forward i
  have hz : ‖C.Y 1‖ ≤ 1 := by rw [C.law.zero,norm_zero]; exact zero_le_one
  have hh := polynomial_lip hp C.card le_rfl hx hz
  rw [← he,← he,map_one,h.law.zero,Pi.zero_apply,sub_zero,C.law.zero,sub_zero,one_pow,mul_one] at hh
  exact hh

theorem inverse_norm (h : U.Arithmetic) (x : C.H) (hx : ‖X (C.ι x)‖ ≤ 1) :
    ‖C.Y x‖ ≤ (P:ℝ) * ‖X (C.ι x)‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (P:ℝ)*‖X (C.ι x)‖)).mpr
  intro i
  obtain ⟨p,hp,_,he⟩ := C.backward i
  have hz : ‖X (C.ι 1)‖ ≤ 1 := by rw [map_one,h.law.zero,norm_zero]; exact zero_le_one
  have hh := polynomial_lip hp (U.card.trans C.large) le_rfl hx hz
  rw [← he,← he,C.law.zero,Pi.zero_apply,sub_zero,map_one,h.law.zero,sub_zero,one_pow,mul_one] at hh
  exact hh

theorem size (h : U.Arithmetic) :
    let _ := C.metric
    ∀ x : C.H, dist 1 x ≤ D * ‖C.Y x‖ := by
  intro _ x
  change dist (C.ι 1) (C.ι x) ≤ _
  rw [map_one]
  by_cases hx : ‖C.Y x‖ ≤ 1
  · refine (h.size _).trans ((mul_le_mul_of_nonneg_left (C.forward_norm h x hx)
      (Nat.cast_nonneg _)).trans ?_)
    rw [← mul_assoc,← Nat.cast_mul]
    have h₁ := Nat.mul_le_mul_right P C.large
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by unfold chartCost; omega)) (norm_nonneg _)
  have hd := (h.pos.trans_le C.large).trans_le (chartCost_le s b)
  exact (h.diameter _ _).trans (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd)
    (le_of_not_ge hx))

theorem lower (h : U.Arithmetic) :
    let _ := C.metric
    ∀ x : C.H, min 1 ‖C.Y x‖ ≤ MarkWave.conjugateCost D s D * dist 1 x := by
  intro _ x
  change _ ≤ _ * dist (C.ι 1) (C.ι x)
  rw [map_one]
  have hm : min 1 ‖C.Y x‖ ≤ (P:ℝ) * min 1 ‖X (C.ι x)‖ := by
    by_cases hx : ‖X (C.ι x)‖ ≤ 1
    · rw [min_eq_right hx]
      exact (min_le_right _ _).trans (C.inverse_norm h x hx)
    rw [min_eq_left (le_of_not_ge hx),mul_one]
    exact (min_le_left _ _).trans (by exact_mod_cast polyCost_pos b s b)
  refine hm.trans ((mul_le_mul_of_nonneg_left (h.lower _) (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_assoc,← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((Nat.mul_le_mul_left P
    (conjugate_mono C.large)).trans ((Nat.le_add_left _ _).trans (le_conjugateCost D s)))) dist_nonneg

end RationalChart
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
