module

public import SarnakK.HeckeBridgeRelativeLayer
public import SarnakK.HeckeBridgeSplitCell

/-!
# Equivariance of the relative quotient under affine substitutions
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

variable (i h : ℕ) (P : Finset (𝓞 K)) (a : ↥P) (r : PrimeAlphabet P a)

theorem commute_lift (z : Rows e s J) :
    (T.layer ha).proj (restrict e (2^i*h) P a r ((T.layer ha).lift z)) =
    Q'.restriction e s P i h a r z := by
  change Q'.records e s (ha.field _) = Q'.records e s (Fields.subst e s _
    (origin e (2^i*h) P a r) a.val (Q'.realize e s z))
  apply congrArg (Q'.records _ _)
  apply Subtype.ext
  funext t
  rw [ha.field_val (Y.stage_restrict ha _ _ _ _ ((T.layer ha).mem z)).1]
  exact ha.raised_val (Q'.realize e s z) _

theorem commute (hx : x ∈ Y.stage ha l) :
    (T.layer ha).proj (restrict e (2^i*h) P a r x) =
    Q'.restriction e s P i h a r ((T.layer ha).proj x) := by
  let D := T.layer ha
  let f := restrict (B := B) e (2^i*h) P a r
  let y := D.lift (D.proj x)
  have hy : y ∈ Y.stage ha l := D.mem _
  have hh : x*y⁻¹ ∈ Y.stage ha (l+1) := by
    rw [← D.kernel _ ((Y.stage ha l).mul_mem hx ((Y.stage ha l).inv_mem hy)),
      D.mul _ hx _ ((Y.stage ha l).inv_mem hy),D.inv hy,← sub_eq_add_neg,sub_eq_zero]
    exact (D.section_proj _).symm
  have h₁ : f x ∈ Y.stage ha l := Y.stage_restrict ha _ _ _ _ hx
  have h₂ : f y ∈ Y.stage ha l := Y.stage_restrict ha _ _ _ _ hy
  have h₃ : f (x*y⁻¹) ∈ Y.stage ha (l+1) := Y.stage_restrict ha _ _ _ _ hh
  rw [map_mul,map_inv,
    ← D.kernel _ ((Y.stage ha l).mul_mem h₁ ((Y.stage ha l).inv_mem h₂)),
    D.mul _ h₁ _ ((Y.stage ha l).inv_mem h₂),D.inv h₂,← sub_eq_add_neg,sub_eq_zero] at h₃
  exact h₃.trans (T.commute_lift ha i h P a r _)

end Directions
end SubgroupModel
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
