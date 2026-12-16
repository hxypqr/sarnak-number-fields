module

public import SarnakK.HeckeBridgeRelativeRows

/-!
# Kernel identification by solving for a subgroup path in logarithmic coordinates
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

namespace Directions

variable (T : Directions Y l Q') (ha : F.Arithmetic)

include T

theorem zero_next (hx : x ∈ Y.stage ha l)
    (hz : Q'.records e s (ha.field x) = 0) : x ∈ Y.stage ha (l+1) := by
  obtain ⟨hx,y,hy,he⟩ := hx
  have hy' := Y.image_le hy
  have hd := ha.graded_sub hx hy'
  have h₁ : ∀ i, F.baseWeight i < l+1 → ∀ t, (ha.field x - ha.field y).val t i = 0 := by
    intro i hi t
    change (ha.field x).val t i - (ha.field y).val t i = 0
    rw [ha.field_val hx,ha.field_val hy',he t i (Nat.le_of_lt_succ hi),sub_self]
  have h₂ : Q'.records e s (ha.field x - ha.field y) = 0 := by
    rw [map_sub,hz,T.target_zero ha hy,sub_self]
  obtain ⟨z,hz',hz''⟩ := T.frame.recover hd Y.V.base_bound h₁ h₂
  let a := Y.arithmetic.raised z
  have h₃ : a ∈ Y.T.image := Y.arithmetic.raised_mem hz'
  have h₄ := Y.image_le h₃
  have h₅ (t : 𝓞 K) (i) (hi : F.baseWeight i ≤ l+1) :
      F.logPoint (a t) i = F.logPoint (x t) i - F.logPoint (y t) i := by
    rw [T.linear_point (in_range h₃ t),Y.arithmetic.raised_val,hz'' t i hi]
    change (ha.field x).val t i - (ha.field y).val t i = _
    rw [ha.field_val hx,ha.field_val hy']
  refine ⟨hx,y*a,Y.T.image.mul_mem hy h₃,?_⟩
  intro t i hi
  have hl (j) (hj : F.baseWeight j < l+1) : F.logPoint (a t) j = F.logPoint 1 j := by
    rw [h₅ t j hj.le,he t j (Nat.le_of_lt_succ hj),sub_self,ha.logPoint_one,Pi.zero_apply]
  have h := ha.logPoint_change (in_range hy' t) (in_range hy' t) (in_range h₄ t)
    S.φ.range.one_mem (fun _ _ => rfl) hl hi
  rw [mul_one,h₅ t i hi,ha.logPoint_one,Pi.zero_apply,sub_self,zero_add,sub_zero] at h
  exact (sub_left_inj.mp h).symm

theorem lift_mem (z : Rows e s J) : ha.raised (Q'.realize e s z) ∈ Y.stage ha l := by
  refine ⟨ha.raised_mem (T.frame.realize_graded z),1,Y.T.image.one_mem,?_⟩
  intro t i hi
  rw [ha.raised_val,T.frame.realize_high z i (Nat.lt_succ_of_le hi).ne,
    Pi.one_apply,ha.logPoint_one,Pi.zero_apply]

def layer : Layer (Y.stage ha l) (Y.stage ha (l+1)) (Rows e s J) where
  sub := Y.stage_sub ha l
  proj x := Q'.records e s (ha.field x)
  mul _ hx _ hy := T.multiply ha hx hy
  kernel _ hx := ⟨T.zero_next ha hx,T.next_zero ha⟩
  lift z := ha.raised (Q'.realize e s z)
  mem := T.lift_mem ha
  section_proj z := by rw [ha.raised_field (T.frame.realize_graded z),Q'.identity]

end Directions
end SubgroupModel
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
