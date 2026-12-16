module

public import SarnakK.HeckeBridgeRelativeAction
public import SarnakK.HeckeBridgeRelativePrice

/-!
# Realization of a quantitative plane for each term of the relative filtration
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

open SplitFrame

def plane {R : ℕ} (hb : logCost s k ≤ u) (hk : k ≤ u) (hc : Q'.Controlled s C)
    (hR : Expansion e P i R) (hh : s+1 ≤ h) :
    Plane F P i h (planeBound e s C R) (planePrice e s C u)
      (Y.stage ha l) (Y.stage ha (l+1)) where
  A := Rows e s J
  layer := T.layer ha
  jet := Rows.jet e s J
  card := hc.card.trans (Nat.le_add_right _ _)
  M := Q'.restriction e s P i h
  R := actBound dK s C (affineRadius e s R)
  pos := Nat.mul_pos (by omega) (Nat.mul_pos hc.pos (blendDen_pos s))
  bound := Nat.le_add_left _ _
  action := hc.action hR (by omega)
  preserves a r _ hx := Y.stage_restrict ha _ _ a r hx
  commute a r x hx := T.commute ha i h P a r hx
  smooth W x _ hx := by
    exact (hc.read_small (ha.read_scale hb hk hh hx)).mono
      (by unfold planePrice; omega)
  rational W x _ hx := by
    have h₁ : 0 < readDen s C := Nat.mul_pos hc.pos (blendDen_pos s)
    exact (hc.read_rational (ha.read_den hb hx)).enlarge
      (Nat.dvd_factorial (Nat.mul_pos h₁ (fieldDen_pos _ _ _))
        (by unfold planePrice; omega))
  small W z hz := by
    have hp : 0 < h := by omega
    have h₁ := hc.write_small (R := 1) (by positivity : 0 < 2^i*h) hz
    exact pack_smooth (ha.write_scale hb hk (T.frame.realize_graded z) h₁)
      (by unfold planePrice; omega)
  rat W z hz := by
    exact pack_increase
      (ha.write_den hb (T.frame.realize_graded z) (hc.write_rational hz) _)
      (by unfold planePrice; omega)

end Directions
end SubgroupModel
end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
