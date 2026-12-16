module

public import SarnakK.MarkWaveErase

/-!
# Path grades and central directions after deletion

Passing to the quotient deletes one column of the graded coordinate
table. The pseudometric only decreases under projection.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s : ℕ}
    (U : Bundle.Flag e S (d+1) k s)

local notation "π" => U.line.quotientMap.π
local notation "Q" => G ⧸ U.line.subgroup

theorem down_graded (f : 𝓞 K → Q) : f ∈ U.down.paths ↔
    (∀ i, (Terms.monomials e (U.baseWeight i)).Spans (fun v => (U.quotientCoord (f v)).1 i)) ∧
    (∀ i : Fin d, (Terms.monomials e (U.weight i.castSucc)).Spans
      (fun v => (U.quotientCoord (f v)).2 i)) := by
  constructor
  · rintro ⟨g,hg,rfl⟩
    obtain ⟨ha,hb⟩ := (U.graded g).mp hg
    change (∀ i, (Terms.monomials e (U.baseWeight i)).Spans
      (fun v => (U.quotientCoord (π (g v))).1 i)) ∧
      (∀ i : Fin d, (Terms.monomials e (U.weight i.castSucc)).Spans
        (fun v => (U.quotientCoord (π (g v))).2 i))
    simp only [quotientCoord_apply,erase]
    exact ⟨ha,fun i => hb i.castSucc⟩
  rintro ⟨ha,hb⟩
  refine ⟨fun v => U.fill (U.quotientCoord (f v)),(U.graded _).mpr ?_,?_⟩
  · simp only [fill_coord]
    refine ⟨ha,fun i => Fin.lastCases ?_ (fun j => ?_) i⟩
    · simp only [Fin.snoc_last]
      exact Terms.monomial_constant e _ 0
    simpa only [Fin.snoc_castSucc] using hb j
  funext v
  exact U.quotientCoord.symm_apply_apply _

variable [IsIsometricSMul Gᵐᵒᵖ G]

def descend {k' : ℕ} (hk : k ≤ k') :
    let _ := U.line.quotientMap.quotMetric
    Bundle.Flag e U.down d k' s := by
  let _ := U.line.quotientMap.quotMetric
  refine {
    I := U.I
    finite := U.finite
    rank := by change S.rank - 1 = d; rw [U.rank,Nat.add_sub_cancel]
    dim := (Nat.add_le_add_left (Nat.le_succ _) _).trans (U.dim.trans hk)
    coord := U.quotientCoord
    zero := ?_
    projection := ?_
    baseWeight := U.baseWeight
    weight := fun i => U.weight i.castSucc
    base_bound := U.base_bound
    bound := fun i => U.bound _
    graded := U.down_graded
    z := fun i t => π (U.z i.castSucc t)
    entry := ?_
    integral := fun i m => U.line.quotientMap.maps _ (U.integral _ _)
    speed := ?_
    action := ?_ }
  · rw [← map_one π,U.quotientCoord_apply]
    funext i
    simp only [erase,U.zero,Pi.zero_apply]
  · intro x y
    obtain ⟨x,rfl⟩ := U.line.quotientMap.onto x
    obtain ⟨y,rfl⟩ := U.line.quotientMap.onto y
    rw [U.quotientCoord_apply,U.quotientCoord_apply]
    exact U.projection x y
  · intro i t
    rw [← map_one π,U.quotientCoord_apply,U.quotientCoord_apply]
    refine Prod.ext ?_ (funext fun j => ?_)
    · simp only [erase,U.entry]
    simp only [erase,U.entry,Pi.single_apply,Fin.castSucc_inj]
  · intro i t
    rw [← map_one π]
    exact (U.line.quotientMap.upper _ _).trans
      ((U.speed _ _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (abs_nonneg _)))
  intro x i t
  obtain ⟨x,rfl⟩ := U.line.quotientMap.onto x
  rw [← map_mul,← map_mul,U.quotientCoord_apply,U.quotientCoord_apply,U.quotientCoord_apply]
  obtain ⟨ha,hb,hc⟩ := U.action x i.castSucc t
  refine ⟨ha,hb,fun j hj => ?_⟩
  simpa only [erase,Pi.single_apply,Fin.castSucc_inj] using
    hc j.castSucc (Fin.castSucc_le_castSucc_iff.mpr hj)

end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
