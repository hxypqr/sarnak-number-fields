module

public import SarnakK.MarkWaveSplitPlane
public import SarnakK.MarkWaveSubgroupGraph
public import SarnakK.HeckeBridgeLogConstruction

/-!
# Passing from adapted logarithmic coordinates to a subgroup graph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b : ℕ} {U : Flag e S (d+1) k s}

namespace LogChart

variable (L : LogChart U b) (H : Subgroup G)

def points (x : ↥H) : U.I ⊕ Fin (d+1) → ℝ := L.X x.val

set_option maxHeartbeats 800000 in
def graph (h : U.Arithmetic) (hk : k ≤ b)
    (hz : ∀ t, U.line.z t ∈ H → t = 0)
    (C : SplitPlane (L.points H) U.space.degree s b) :
    SubgroupGraph U (substitutionCost s b) := by
  have hc : Fintype.card (U.I ⊕ Fin (d+1)) ≤ b := U.card.trans hk
  have hc' : Fintype.card U.I ≤ b := by rw [Fintype.card_sum] at hc; omega
  have hs := (h.degree_pos (.inr (Fin.last d))).trans_le (U.grade_bound _)
  have hw (i) : 0 < C.grade i := by
    obtain ⟨j,hj⟩ := C.inherited i
    rw [hj]
    exact h.degree_pos j
  have hv (i) : C.grade i ≤ s := by
    obtain ⟨j,hj⟩ := C.inherited i
    rw [hj]
    exact U.grade_bound j
  let v (x : ↥H) : U.I ⊕ Fin (d+1) → ℝ := U.space.coord x.val
  have hf : FilteredFormula s b U.space.degree U.space.degree v (L.points H) := by
    intro i
    obtain ⟨p,hp,hd,he⟩ := L.forward i
    exact ⟨p,hp,hd,fun x => he x.val⟩
  have hg : FilteredFormula s b U.space.degree U.space.degree (L.points H) v := by
    intro i
    obtain ⟨p,hp,hd,he⟩ := L.backward i
    exact ⟨p,hp,hd,fun x => he x.val⟩
  have ht : FormulaOn s b (fun x : ↥H => (U.coord x.val).1)
      (fun x => L.points H x ∘ Sum.inl) := by
    intro i
    obtain ⟨p,hp,he⟩ := L.sectionPoly i
    exact ⟨p,hp,fun x => he x.val⟩
  refine {
    H := ↥H
    ι := H.subtype
    free := fun t ht => hz t ?_
    a := C.a
    r := C.r
    Y := C.Y
    zero := C.origin 1 L.zero
    w := C.grade
    pos := hw
    bound := hv
    order := C.order
    forward := C.forward.comp e hg (C.dim.trans hc) hc hw U.grade_bound
    backward := hf.comp e C.backward hc hc h.degree_pos hv
    base := fun x y he => L.base _ _ (congrFun (C.base x y he))
    sectionPoly := ht.linear_comp C.read hc' hc' hs }
  obtain ⟨x,hx⟩ := ht
  exact hx ▸ x.property

end LogChart
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
