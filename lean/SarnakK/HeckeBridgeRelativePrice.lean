module

public import SarnakK.HeckeBridgeRelativeScale
public import SarnakK.HeckeBridgeRelativeDenominator
public import SarnakK.HeckeBridgeSplitCell
public import SarnakK.HeckeBridgeProjectionFinish

/-!
# A single tower-bounded price for all layers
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

open SplitFrame

def planeBound (e : Coordinates K) (s C R : ℕ) :=
  C + actBound (Module.finrank ℚ K) s C (affineRadius e s R)

def planePrice (e : Coordinates K) (s C b W : ℕ) :=
  readBound s C * readScale e s b W + readDen s C * fieldDen s b W +
    writeScale (Module.finrank ℚ K) s b W + raiseDen s b W

theorem planeBound_tower (e : Coordinates K) (s R : ℕ) {C : ℕ → ℕ} (hC : TowerBound C) :
    TowerBound (fun n => planeBound e s (C n) R) :=
  hC.add (((TowerBound.const 1).add ((hC.mul (TowerBound.const (blendNorm s))).mul
    (TowerBound.const (writeBound dK s (affineRadius e s R))))).mul
      (hC.mul (TowerBound.const (blendDen s))))

theorem planePrice_tower (e : Coordinates K) (s : ℕ) {C b : ℕ → ℕ}
    (hC : TowerBound C) (hb : TowerBound b) :
    Price (fun n => planePrice e s (C n) (b n)) := by
  intro W hW
  have hs := TowerBound.const s
  have h₁ := reach_tower hb hs ((TowerBound.const 1).add
    ((TowerBound.const (boxNat s dK (componentRadius e s))).mul hW))
  have h₂ := cost_tower (factorial_size hb) hs (factorial_size hW)
  have h₃ := reach_tower hb hs ((TowerBound.const 1).add
    ((TowerBound.const (writeBound dK s 1)).mul hW))
  have h₄ := h₂.mul (TowerBound.const ((1*s.factorial)^s))
  exact ((((hC.mul (TowerBound.const (blendNorm s))).mul h₁).add
    ((hC.mul (TowerBound.const (blendDen s))).mul h₂)).add h₃).add h₄

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
