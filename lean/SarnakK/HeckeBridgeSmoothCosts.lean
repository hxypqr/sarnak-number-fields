module

public import SarnakK.HeckeBridgeGridDistance
public import SarnakK.HeckeBridgeLiftCosts

/-!
# Polynomial height costs for rescaling a smooth trajectory
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting

namespace Interpolation
open Polynomial
variable {d q D m i j : ℕ} {x y : ℝ}

open OrdinaryLaw Malcev
variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {b p : 𝓞 K} {n h L : ℕ} {B R : ℝ} {f : 𝓞 K → ℝ}
local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)
local notation "dK" => Module.finrank ℚ K

open Hecke

def growthNat (d R : ℕ) := (d+1) * (2*(d+1)*(R+1))^d
def boxNat (d n R : ℕ) := (growthNat d R)^n
def lipNat (d n R : ℕ) := d * growthNat d (2*R) * boxNat d n (R+1)

theorem box_cast (d n r : ℕ) : (boxNat d n r : ℝ) = boxCost d n r := by
  simp only [boxNat,growthNat,boxCost,growth,amp]
  push_cast
  rfl

theorem lip_cast (d n r : ℕ) : (lipNat d n r : ℝ) = lipCost d n r := by
  simp only [lipNat,growthNat,boxNat,lipCost,boxCost,growth,amp]
  push_cast
  rfl

/-- The increment bound on the full closed box is totalStep / L. -/
def totalStep (d D k C Q : ℕ) := k * boxNat d D 2 * C * Q

/-- A smaller box on which the trajectory stays near the identity. -/
def shrink (d D k C Q : ℕ) := 1 + C * D * totalStep d D k C Q

def smoothThreshold (d D k C Q : ℕ) :=
  (d+2) * shrink d D k C Q + C*Q

def smoothRange (d D k C Q : ℕ) := boxNat d D (2*shrink d D k C Q)

theorem growthNat_tower {d r : ℕ → ℕ} (hd : TowerBound d) (hr : TowerBound r) :
    TowerBound (fun m => growthNat (d m) (r m)) :=
  (hd.add (TowerBound.const 1)).mul (variable_power
    (((TowerBound.const 2).mul (hd.add (TowerBound.const 1))).mul (hr.add (TowerBound.const 1))) hd)

theorem boxNat_tower {d r n : ℕ → ℕ} (hd : TowerBound d) (hn : TowerBound n)
    (hr : TowerBound r) : TowerBound (fun m => boxNat (d m) (n m) (r m)) :=
  variable_power (growthNat_tower hd hr) hn

theorem lipNat_tower {d r n : ℕ → ℕ} (hd : TowerBound d) (hn : TowerBound n)
    (hr : TowerBound r) : TowerBound (fun m => lipNat (d m) (n m) (r m)) :=
  (hd.mul (growthNat_tower hd ((TowerBound.const 2).mul hr))).mul
    (boxNat_tower hd hn (hr.add (TowerBound.const 1)))

theorem shrink_tower {d k C Q : ℕ → ℕ} (D : ℕ) (hd : TowerBound d) (hk : TowerBound k)
    (hC : TowerBound C) (hQ : TowerBound Q) :
    TowerBound (fun n => shrink (d n) D (k n) (C n) (Q n)) :=
  (TowerBound.const 1).add ((hC.mul (TowerBound.const D)).mul
    (((hk.mul (boxNat_tower hd (TowerBound.const D) (TowerBound.const 2))).mul hC).mul hQ))

theorem smoothThreshold_tower {d k C Q : ℕ → ℕ} (D : ℕ) (hd : TowerBound d) (hk : TowerBound k)
    (hC : TowerBound C) (hQ : TowerBound Q) :
    TowerBound (fun n => smoothThreshold (d n) D (k n) (C n) (Q n)) :=
  ((hd.add (TowerBound.const 2)).mul (shrink_tower D hd hk hC hQ)).add (hC.mul hQ)

theorem smoothRange_tower {d k C Q : ℕ → ℕ} (D : ℕ) (hd : TowerBound d) (hk : TowerBound k)
    (hC : TowerBound C) (hQ : TowerBound Q) :
    TowerBound (fun n => smoothRange (d n) D (k n) (C n) (Q n)) :=
  boxNat_tower hd (TowerBound.const D) ((TowerBound.const 2).mul (shrink_tower D hd hk hC hQ))

end Interpolation
end Lifting
end SarnakK.PrimeTransfer.MarkWave
