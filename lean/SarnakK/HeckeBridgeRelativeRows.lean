module

public import SarnakK.HeckeBridgeRelativeFiltration

/-!
# The logarithmic row projection vanishes on the next subgroup
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
variable {K : Type} [Field K] [NumberField K]
variable {G H B : Type} [Group G] [Group H] [Group B]

namespace Bundle.Flag
open Interpolation Malcev Hecke OrdinaryLaw
variable {e : Coordinates K} {d k s u v n h i L D Q M : ℕ} {P : Finset (𝓞 K)}
    [PseudoMetricSpace G] {S : Bundle K G B} {F : Flag e S d k s}
    {g γ E R : 𝓞 K → G}
local notation "dK" => Module.finrank ℚ K
local notation "X" => F.space.coord

open Transport
variable {r q W C Z N V : ℕ} {x y : 𝓞 K → B}

variable {b j l m : ℕ}

namespace SubgroupModel
variable {Y : SubgroupModel F b} {J : ℕ → Type} [∀ j, Fintype (J j)]
    {Q' : SplitFrame F.I J}

/-- A frame for the homogeneous parts of the image of the subgroup in logarithmic
coordinates at level l+1. -/
structure Directions (Y : SubgroupModel F b) (l : ℕ) (Q' : SplitFrame F.I J) where
  matrix : Matrix F.I Y.V.I ℚ
  linear : ∀ x, F.principalLog (Y.ι x) = evaluateMatrix matrix (Y.V.principalLog x)
  frame : QuotientFrame F.baseWeight Y.V.baseWeight matrix (l+1) Q'

namespace Directions

variable (T : Directions Y l Q') (ha : F.Arithmetic)

theorem linear_point {a : B} (h : a ∈ Y.T.φ.range) :
    F.logPoint a = evaluateMatrix T.matrix (Y.V.logPoint a) := by
  obtain ⟨x,rfl⟩ := h
  rw [Y.V.logPoint_map,← Y.inc.projection,F.logPoint_map,T.linear]

include T

theorem target_zero (hx : x ∈ Y.T.image) :
    Q'.records e s (ha.field x) = 0 := by
  apply T.frame.kills (Y.arithmetic.field_graded hx)
  intro t
  rw [ha.field_val (Y.image_le hx),Y.arithmetic.field_val hx]
  exact T.linear_point (in_range hx t)

theorem next_zero (hx : x ∈ Y.stage ha (l+1)) :
    Q'.records e s (ha.field x) = 0 := by
  obtain ⟨hx,y,hy,he⟩ := hx
  rw [← sub_zero (Q'.records _ _ _),← T.target_zero ha hy,← map_sub,T.target_zero ha hy]
  apply T.frame.kills_high
  intro t i hi
  change (ha.field x).val t i - (ha.field y).val t i = 0
  rw [ha.field_val hx,ha.field_val (Y.image_le hy),he t i hi,sub_self]

theorem multiply (hx : x ∈ Y.stage ha l) (hy : y ∈ Y.stage ha l) :
    Q'.records e s (ha.field (x*y)) =
      Q'.records e s (ha.field x) + Q'.records e s (ha.field y) := by
  obtain ⟨hx,x',hx',he⟩ := hx
  obtain ⟨hy,y',hy',hf⟩ := hy
  have h₁ := Y.image_le hx'
  have h₂ := Y.image_le hy'
  have hh : Q'.records e s
      ((ha.field (x*y) - ha.field (x'*y')) -
       ((ha.field x - ha.field x') + (ha.field y - ha.field y'))) = 0 := by
    apply T.frame.kills_high
    intro t i hi
    apply sub_eq_zero.mpr
    simp only [Submodule.coe_sub,Submodule.coe_add,Pi.sub_apply,Pi.add_apply,
      ha.field_val (S.image.mul_mem hx hy),ha.field_val (S.image.mul_mem h₁ h₂),
      ha.field_val hx,ha.field_val hy,ha.field_val h₁,ha.field_val h₂,Pi.mul_apply]
    exact ha.logPoint_change (in_range hx t) (in_range h₁ t) (in_range hy t) (in_range h₂ t)
      (fun j hj => he t j (Nat.le_of_lt_succ hj)) (fun j hj => hf t j (Nat.le_of_lt_succ hj)) hi
  simpa only [map_sub,map_add,T.target_zero ha hx',T.target_zero ha hy',
    T.target_zero ha (Y.T.image.mul_mem hx' hy'),sub_zero,sub_eq_zero] using hh

end Directions
end SubgroupModel
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
