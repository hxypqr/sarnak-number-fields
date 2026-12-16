module

public import SarnakK.HeckeBridgeRelativePlane
public import SarnakK.HeckeBridgeFlagProper
public import SarnakK.CharBridgePlaneFinal
public import SarnakK.CharBridgeRecFinal
public import SarnakK.CornerDensity

/-!
# Quantitative projected transport from the prime linear forms estimate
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

/-- Successive logarithmic layers give a uniform projection plan of
length s for every admissible subgroup. -/
theorem admits_planes (A : BallSupply K) (e : Coordinates K) (s : ℕ) :
    AdmitsPlanes A e s := by
  intro u hu _
  obtain ⟨C,hC,hL⟩ := linear_planes
  obtain ⟨R,hR⟩ := expansion e
  obtain ⟨v,hv,he⟩ := triple_tower hu (fun _ k _ _ => logCost s k)
    (fun _ _ _ hk _ _ => logCost_tower s hk)
  refine ⟨s,fun n => planeBound e s (C (u n)) R,fun _ => s+1,
    fun n => planePrice e s (C (u n)) (v n+u n),
    planeBound_tower e s R (hC _ hu),TowerBound.const (s+1),
    planePrice_tower e s (hC _ hu) (hv.add hu),?_⟩
  intro n i hi P ξ c h hcell hh G B _ _ _ _ S d k b F ha hk Y hb
  refine ⟨Y.stage ha,⟨Y.stage_start ha,fun j _ => Y.stage_inside ha _,?_⟩,Y.stage_end ha⟩
  intro l _
  obtain ⟨Z,hZ,hZ',hm⟩ := Y.linear_image ha
  have h₁ : Fintype.card F.I ≤ u n :=
    (Nat.le_add_right _ (d+1)).trans (F.dim.trans hk)
  have h₂ : Fintype.card Y.V.I ≤ u n :=
    (Nat.le_add_right _ Y.T.rank).trans (Y.V.dim.trans hb)
  obtain ⟨J,_,Q',hc,hq⟩ := hL (u n) s (l+1) F.baseWeight Y.V.baseWeight Z h₁ h₂
    (fun i j => (hZ i j).trans hb) (fun i j => (hZ' i j).trans hb)
  let T : Y.Directions l Q' := ⟨Z,hm,hq⟩
  exact ⟨T.plane ha ((he n k k k hk hk hk).trans (Nat.le_add_right _ _))
    (hk.trans (Nat.le_add_left _ _)) hc (hR hcell) (hi.trans hh.index_le)⟩

theorem projected_of_kai (hk : PrimeClasses.KaiLinear e) (A : BallSupply K) (s : ℕ) :
    ProjectedTransport A e s :=
  projected_of_planes (scalar_recurrence hk A s) (admits_planes A e s)

theorem descent_of_detections {A : BallSupply K}
    (hk : PrimeClasses.KaiLinear e) (hd : Detections e s) :
    (Kernel e (Tag.family (RationalFlag e s))).Descent A :=
  descent_of_transport hd (projected_of_kai hk A s)

end Bundle.Flag
end Lifting
end SarnakK.PrimeTransfer.MarkWave
