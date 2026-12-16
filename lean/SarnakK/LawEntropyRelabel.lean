module

public import SarnakK.LawEntropyScales

/-!
# Changing the slot indexing in a layout

A reindexing preserves the common tuple law, the periodic marks and
the nominal volumes. Its full period must still resolve the original
one, including for labels outside the selected tuple.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K]

structure SlotMap (X Y : EntropySlots K) where
  index : X.Tuple ≃ Y.Tuple
  prob : ∀ b, Y.prob (index b) = X.prob b
  mark : ∀ b y, Y.mark (index b) y = X.mark b y
  size : ∀ b, Y.spanSize (index b) = X.spanSize b
  period : X.period ≤ Y.period

def SlotMap.nil (X : EntropySlots K) [IsEmpty X.S] : SlotMap X (EntropySlots.empty K) where
  index := {
    toFun := fun _ => EntropySlots.nil K
    invFun := fun _ s => isEmptyElim s
    left_inv := fun _ => funext fun s => isEmptyElim s
    right_inv := fun _ => funext fun s => nomatch s }
  prob b := (EntropySlots.empty_prob K).trans (Finset.prod_eq_one
    (f := fun s => slotWeights (X.I s) (X.x s) (b s)) fun s _ => isEmptyElim s).symm
  mark b y := (EntropySlots.empty_mark K y).trans
    (show X.mark b y = 1 from Finset.prod_eq_one fun s _ => isEmptyElim s).symm
  size b := (show (EntropySlots.empty K).spanSize (EntropySlots.nil K) = 1 from
    Finset.prod_eq_one fun s _ => nomatch s).trans
    (show X.spanSize b = 1 from Finset.prod_eq_one fun s _ => isEmptyElim s).symm
  period := le_iInf fun l => nomatch l.1

variable [NumberField K] {e : Coordinates K} {R : ℕ → ℝ} {U : Ultrafilter ℕ}
    {H G : EntropyHistory e R U} {X : EntropySlots K}
    (D : EntropyLayout H G) (r : SlotMap X D.slots)

def EntropyLayout.relabel : EntropyLayout H G where
  suffix := D.suffix
  slots := X
  index := r.index.trans D.index
  prob := fun b => (D.prob (r.index b)).trans (r.prob b)
  weight := fun i b y => (D.weight i (r.index b) y).trans
    (congrArg ((H.state i).value y * ·) (r.mark b y))

theorem EntropyLayout.relabel_resolves (h : D.Resolves) : (D.relabel r).Resolves :=
  fun i b => (inf_le_inf_left _ r.period).trans (h i (r.index b))

theorem EntropyLayout.relabel_scales {φ ψ : EntropyState e R U → ℝ}
    (h : D.Scales φ ψ) : (D.relabel r).Scales φ ψ :=
  fun i b => (h i (r.index b)).trans (congrArg (φ (H.state i) * ·) (r.size b))

end SarnakK.OrdinaryLaw
