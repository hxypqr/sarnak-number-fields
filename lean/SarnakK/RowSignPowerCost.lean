module

public import SarnakK.RowSignPowerTools
public import SarnakK.RowSignRoom
public import SarnakK.RowSignValid
public import SarnakK.RowSignError

/-!
# Uniform polynomial majorants for the schedule and all numerical costs
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.SimLift
open NumberField Matrix MvPolynomial
open scoped Classical BigOperators ComplexConjugate

variable {ι : Type} {D B T f g : ι → ℝ} {k : ℕ}

theorem ladder_degrees (k j : ℕ) :
    ∃ s : ℕ, ∀ {B T : ℝ} (L : Ladder B T k), L.deg j = s := by
  induction j with
  | zero => exact ⟨k+k,fun L => L.start⟩
  | succ j ih =>
    obtain ⟨s,hs⟩ := ih
    exact ⟨s+s+(s+s),fun L => by rw [L.next,hs]⟩

namespace PowerBound

theorem merge (hb : PowerBound D B) (ht : PowerBound D T) (k : ℕ) :
    PowerBound D (fun i => mergePrice (B i) (T i) k) := by
  have hu := ht.mul (ht.pow k)
  exact (ht.pow 2).add (((two hb.base).mul hu).add (hb.mul (hu.pow 2)))

theorem transit (hb : PowerBound D B) (ht : PowerBound D T) (k : ℕ) :
    PowerBound D (fun i => transitPrice (B i) (T i) k) :=
  hb.merge (hb.merge ht k) (k+k)

theorem step (hb : PowerBound D B) (ht : PowerBound D T)
    (L : ∀ i, Ladder (B i) (T i) k) (j : ℕ) :
    PowerBound D (fun i => (L i).cost j) := by
  induction j with
  | zero => simp only [Ladder.initial]; exact hb.merge ht _
  | succ j ih =>
    obtain ⟨s,hs⟩ := ladder_degrees k j
    simp only [Ladder.advance,hs]
    exact hb.transit ih s

theorem shift (ht : PowerBound D T) (r k : ℕ) :
    PowerBound D (fun i => (shiftCost r (T i) k:ℝ)) := by
  let h := two ht.base
  unfold shiftCost
  push_cast
  exact ((h.mul (h.mul (ht.mul (h.pow k))).ceil).add (one ht.base)).pow r

theorem space (hc : PowerBound D f) (ht : PowerBound D T) (d : ℕ) :
    PowerBound D (fun i => (occupancy d (f i) (T i):ℝ)) := by
  have h := const hc.base (show (0:ℝ) ≤ 3 by norm_num)
  unfold occupancy
  push_cast
  exact (((two hc.base).mul ((h.mul (hc.pow 5)).mul ht).ceil).add (one hc.base)).pow d

theorem width (ht : PowerBound D T) (d : ℕ) :
    PowerBound D (fun i => gridWidth d (T i)) :=
  ((((two ht.base).mul ht.ceil).add (one ht.base)).mul
    (const ht.base (Nat.cast_nonneg d))).add (one ht.base)

theorem initial (hc : PowerBound D f) (hb : PowerBound D B)
    (hf : PowerBound D g) (ht : PowerBound D T) (k : ℕ) :
    PowerBound D (fun i => initialCost k (f i) (B i) (g i) (T i)) := by
  have hu := (one hc.base).add (hc.mul (hc.add hb))
  exact hu.add (((hf.mul ht).mul ((hc.pow 2).pow k)).mul (hu.pow k))

theorem central (hb : PowerBound D B) (hf : PowerBound D f) (hg : PowerBound D g) :
    PowerBound D (fun i => centralCost (B i) (f i) (g i)) :=
  (hf.add ((hb.mul hf).mul hg)).add
    ((hb.mul (hf.add hg)).mul (hf.add ((two hb.base).mul hg)))

theorem err (σ : Type) [Fintype σ] (d k : ℕ) {C Q X H F : ι → ℝ}
    (hb : PowerBound D B) (hc : PowerBound D C) (hq : PowerBound D Q)
    (ht : PowerBound D T) (hx : PowerBound D X) (hh : PowerBound D H)
    (hf : PowerBound D F) :
    PowerBound D (fun i => errorCost σ d k (B i) (C i) (Q i) (T i) (X i) (H i) (F i)) :=
  hf.mul (hb.central (ht.mul ((((one hb.base).add hc).add hx).pow k))
    (((const hb.base (termCount_pos σ d).le).mul hh).mul ((hc.mul hq).pow d)))

end PowerBound

end SarnakK.SimLift
