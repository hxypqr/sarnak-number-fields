module

public import SarnakK.MarkWavePulledLaws
public import SarnakK.MarkWaveSubgroupGraph

/-!
# Coordinate laws and a rational chart from a subgroup graph
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
open NumberField Malcev Hecke
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {G B : Type} [Group G] [Group B] [PseudoMetricSpace G]
    {S : Bundle K G B} {d k s b u : ℕ} {U : Flag e S (d+1) k s}

def graphCost (s u b : ℕ) := tripleCost s (u+u+b+1)

theorem graphCost_tower {s u b : ℕ → ℕ} (hs : TowerBound s) (hu : TowerBound u)
    (hb : TowerBound b) : TowerBound (fun n => graphCost (s n) (u n) (b n)) :=
  tripleCost_tower hs (((hu.add hu).add hb).add (TowerBound.const 1))

theorem le_graphCost (s u b : ℕ) : b ≤ graphCost s u b :=
  le_trans (by omega : b ≤ u+u+b+1) (le_tripleCost _ _)

theorem le_graphCost_left (s u b : ℕ) : u ≤ graphCost s u b :=
  le_trans (by omega : u ≤ u+u+b+1) (le_tripleCost _ _)

namespace SubgroupGraph

variable (C : SubgroupGraph U b)

theorem law (h : U.Arithmetic) (hu : k ≤ u) : CoordinateLaws s (graphCost s u b) C.Y := by
  let D := u+u+b+1
  have hb : b ≤ D := by unfold D; omega
  have hk : k ≤ D := by unfold D; omega
  have ha := U.card
  have hc := C.dimension h
  have hf : FormulaOn s D C.Y (U.space.coord ∘ C.ι) := by
    intro i
    obtain ⟨p,hp,_,he⟩ := C.forward i
    exact ⟨p,hp.mono le_rfl hb,he⟩
  have ht : FormulaOn s D (U.space.coord ∘ C.ι) C.Y := by
    intro i
    obtain ⟨p,hp,_,he⟩ := C.backward i
    exact ⟨p,hp.mono le_rfl hb,he⟩
  have hx := (h.law.mono le_rfl hk).pull (by unfold D; omega) C.ι
    (by unfold D; omega) (by unfold D; omega) C.zero hf ht
  exact C.space.reduce_laws hx C.pos C.bound

def chart (h : U.Arithmetic) (hu : k ≤ u) : RationalChart U (graphCost s u b) where
  H := C.H
  ι := C.ι
  a := C.a
  r := C.r
  smaller := C.smaller
  dim := by
    simpa only [Fintype.card_sum,Fintype.card_fin] using
      (C.dimension h).trans (hu.trans (le_graphCost_left s u b))
  large := hu.trans (le_graphCost_left s u b)
  Y := C.Y
  w := C.w
  pos := C.pos
  bound := C.bound
  order := C.order
  law := C.law h hu
  forward i := by
    obtain ⟨p,hp,hd,he⟩ := C.forward i
    exact ⟨p,hp.mono le_rfl (le_graphCost _ _ _),hd,he⟩
  backward i := by
    obtain ⟨p,hp,hd,he⟩ := C.backward i
    exact ⟨p,hp.mono le_rfl (le_graphCost _ _ _),hd,he⟩
  base := C.base
  sectionPoly i := by
    obtain ⟨p,hp,he⟩ := C.sectionPoly i
    exact ⟨p,hp.mono le_rfl (le_graphCost _ _ _),he⟩

end SubgroupGraph
end SarnakK.PrimeTransfer.MarkWave.Lifting.Bundle.Flag
