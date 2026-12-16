module

public import SarnakK.LawEntropySlots
public import SarnakK.LawEntropySuffix

/-!
# The weight of a prefix followed by a whole suffix

The history equivalence carries both its probability and its product
of selected cell marks. Evaluating weights on integral representatives
makes these identities independent of the nesting of intersections of
ideals in the successive entropy states.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U}

def EntropyState.value (A : EntropyState e R U) (y : 𝓞 K) : ℝ :=
  A.W (Ideal.Quotient.mk A.q y)

abbrev EntropyLayer.slots (L : EntropyLayer A) : EntropySlots K where
  S := L.S
  J := L.J
  I := L.I
  p := fun s j i => L.p ⟨s,⟨j,i⟩⟩
  finiteResidues := fun s j i => L.finiteResidues ⟨s,⟨j,i⟩⟩
  x := L.x
  twoLabels := L.twoLabels
  twoResidues := fun s j i => L.twoResidues ⟨s,⟨j,i⟩⟩
  v := L.v
  nonzero := fun s j i => L.nonzero ⟨s,⟨j,i⟩⟩
  mass_pos := L.mass_pos
  norm_pos := L.norm_pos
  mass_le := L.mass_le
  lower := fun s j i => by rw [ideal_quotient_card]; exact L.lower s j i
  upper := fun s j i => by rw [ideal_quotient_card]; exact L.upper s j i
  small_cell := L.small_cell

theorem EntropyLayer.child_value (L : EntropyLayer A) (j : L.Child) (y : 𝓞 K) :
    (L.child j).value y = A.value y * L.slots.mark j y := by
  simp only [EntropyState.value,child,RowExtension.successor,combinedWeight,IdealLaw.crt_mk]
  rfl

structure EntropyLayout (H G : EntropyHistory e R U) where
  suffix : EntropySuffix H G
  slots : EntropySlots K
  index : slots.Tuple ≃ suffix.Index
  prob : ∀ j, suffix.prob (index j) = slots.prob j
  weight : ∀ i j y, (G.state (suffix.join (i,index j))).value y =
    (H.state i).value y * slots.mark j y

variable {H G F : EntropyHistory e R U}

def EntropyLayout.refl (H : EntropyHistory e R U) : EntropyLayout H H where
  suffix := EntropySuffix.refl H
  slots := EntropySlots.empty K
  index := {
    toFun := fun _ => ()
    invFun := fun _ => EntropySlots.nil K
    left_inv := fun _ => funext fun s => nomatch s
    right_inv := by rintro ⟨⟩; rfl }
  prob j := by
    have hj : j = EntropySlots.nil K := funext fun s => nomatch s
    rw [hj]
    exact (EntropySlots.empty_prob K).symm
  weight i j y := by
    have hj : j = EntropySlots.nil K := funext fun s => nomatch s
    rw [hj,EntropySlots.empty_mark,mul_one]
    rfl

def EntropyLayout.trans (D : EntropyLayout H G) (E : EntropyLayout G F) :
    EntropyLayout H F where
  suffix := D.suffix.trans E.suffix
  slots := D.slots.concat E.slots
  index := (D.slots.join E.slots).symm.trans (Equiv.prodCongr D.index E.index)
  prob j := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (D.slots.join E.slots).surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,EntropySlots.prob_join]
    exact congrArg₂ (· * ·) (D.prob a) (E.prob b)
  weight i j y := by
    obtain ⟨⟨a,b⟩,rfl⟩ := (D.slots.join E.slots).surjective j
    simp only [Equiv.trans_apply,Equiv.symm_apply_apply,EntropySlots.mark_join]
    change (F.state (E.suffix.join (D.suffix.join (i,D.index a),E.index b))).value y = _
    rw [E.weight,D.weight,mul_assoc]

structure CommonMarks (L : H.Layers) extends CommonCells L where
  marks : ∀ i j y, (L i).slots.mark (matchCell i j) y = (L ref).slots.mark j y

def CommonMarks.layout {L : H.Layers} (h : CommonMarks L) : EntropyLayout H (H.expand L) where
  suffix := h.toCommonCells.suffix
  slots := (L h.ref).slots
  index := Equiv.refl _
  prob _ := rfl
  weight i j y := by
    change ((L i).child (h.matchCell i j)).value y = _
    rw [EntropyLayer.child_value,h.marks]

variable {n : ℕ} (S : EntropySchedule e R U n)

theorem EntropySchedule.layout (m k : ℕ) (hm : m ≤ k) (hk : k ≤ n)
    (h : ∀ j, m ≤ j → ∀ hj : j < k, Nonempty (CommonMarks (S.layer j (hj.trans_le hk)))) :
    Nonempty (EntropyLayout (S.history m) (S.history k)) := by
  have hi (j : ℕ) (h₁ : m ≤ j) (h₂ : j ≤ k) :
      Nonempty (EntropyLayout (S.history m) (S.history j)) := by
    induction j, h₁ using Nat.le_induction with
    | base => exact ⟨EntropyLayout.refl _⟩
    | succ j hj ih =>
      have hjk : j < k := h₂
      obtain ⟨D⟩ := ih hjk.le
      obtain ⟨c⟩ := h j hj hjk
      rw [S.link j (hjk.trans_le hk)]
      exact ⟨D.trans c.layout⟩
  exact hi k hm le_rfl

end SarnakK.OrdinaryLaw
