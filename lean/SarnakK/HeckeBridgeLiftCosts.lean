module

public import SarnakK.HeckeBridgeSubgroupLift

/-!
# Tower bounds for the subgroup step, including variable degree
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave
open NumberField Filter
open scoped Classical BigOperators

namespace Lifting
open MvPolynomial

open Hecke
variable {D d q r M u L : ℕ → ℕ}

theorem cost_tower (hD : TowerBound D) (hd : TowerBound d) (hq : TowerBound q) :
    TowerBound (fun n => cost (D n) (d n) (q n)) :=
  hD.mul (variable_power hq hd)

theorem productCost_tower (hD : TowerBound D) (hd : TowerBound d)
    (hq : TowerBound q) (hr : TowerBound r) :
    TowerBound (fun n => productCost (D n) (d n) (q n) (r n)) :=
  cost_tower hD hd (hq.mul hr)

theorem period_tower (hM : TowerBound M) (hD : TowerBound D) (hd : TowerBound d)
    (hq : TowerBound q) :
    TowerBound (fun n => period (M n) (D n) (d n) (q n)) :=
  hM.mul (productCost_tower hD hd (cost_tower hD hd hq) hq)

theorem errorCost_tower (hD : TowerBound D) (hd : TowerBound d) (hq : TowerBound q) :
    TowerBound (fun n => errorCost (D n) (d n) (q n)) :=
  productCost_tower hD hd (cost_tower hD hd hq)
    (productCost_tower hD hd (cost_tower hD hd (cost_tower hD hd hq)) hq)

theorem extensionCost_tower (hD : TowerBound D) (hd : TowerBound d) (hq : TowerBound q) :
    TowerBound (fun n => extensionCost (D n) (d n) (q n)) :=
  productCost_tower hD hd hq (errorCost_tower hD hd hq)

theorem testCost_tower (hu : TowerBound u) (hL : TowerBound L) (hq : TowerBound q) :
    TowerBound (fun n => testCost (u n) (L n) (q n)) :=
  (hu.mul hq).add (hu.mul (((TowerBound.const 1).add hL).add (hL.pow 2)))

namespace Bundle

theorem inversePeriod_tower (hM : TowerBound M) (hD : TowerBound D) (hd : TowerBound d)
    (hq : TowerBound q) :
    TowerBound (fun n => inversePeriod (M n) (D n) (d n) (q n)) :=
  period_tower hM hD hd (errorCost_tower hD hd hq)

theorem latticeStep_tower (hM : TowerBound M) (hD : TowerBound D) (hd : TowerBound d)
    (hq : TowerBound q) :
    TowerBound (fun n => latticeStep (M n) (D n) (d n) (q n)) := by
  have he := extensionCost_tower hD hd hq
  exact hM.mul (productCost_tower hD hd
    (productCost_tower hD hd (cost_tower hD hd he) (cost_tower hD hd (TowerBound.const 1))) he)

theorem subgroupCost_tower (hM : TowerBound M) (hD : TowerBound D) (hd : TowerBound d)
    (hq : TowerBound q) (hu : TowerBound u) (hL : TowerBound L) :
    TowerBound (fun n => subgroupCost (M n) (D n) (d n) (q n) (u n) (L n)) :=
  testCost_tower hu hL (period_tower hM hD hd (extensionCost_tower hD hd hq))

theorem inversePeriod_pos {M D d q : ℕ} (hM : 0 < M) (hD : 0 < D) (hq : 0 < q) :
    0 < inversePeriod M D d q :=
  period_pos hM hD (errorCost_pos hD hq)

theorem latticeStep_pos {M D d q : ℕ} (hM : 0 < M) (hD : 0 < D) (hq : 0 < q) :
    0 < latticeStep M D d q :=
  Nat.mul_pos hM (conjugateCost_pos hD hD (extensionCost_pos hD hq))

end Bundle
end Lifting
end SarnakK.PrimeTransfer.MarkWave
