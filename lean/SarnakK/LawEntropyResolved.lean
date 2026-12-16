module

public import SarnakK.LawEntropyLayout

/-!
# The common period resolves every selected prefix

At each stage the fresh slots are fixed before the earlier histories
are read. Only their geometry can depend on the history. This condition
supplies the common choice law, the common marks and the refinement of
all the individual periods by the full prefix period.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open Filter NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {H G F : EntropyHistory e R U}

def EntropySlots.period (A : EntropySlots K) : Ideal (𝓞 K) := ⨅ l, A.ideals l

omit [NumberField K] in
theorem EntropySlots.period_left (A B : EntropySlots K) :
    (A.concat B).period ≤ A.period := by
  refine le_iInf fun l => ?_
  exact iInf_le (A.concat B).ideals ⟨Sum.inl l.1,l.2.1,l.2.2⟩

omit [NumberField K] in
theorem EntropySlots.period_right (A B : EntropySlots K) :
    (A.concat B).period ≤ B.period := by
  refine le_iInf fun l => ?_
  exact iInf_le (A.concat B).ideals ⟨Sum.inr l.1,l.2.1,l.2.2⟩

omit [NumberField K] in
theorem EntropySlots.period_tuple (A : EntropySlots K) (j : A.Tuple) :
    A.period ≤ ⨅ l, chosenIdeals A.ideals j l :=
  le_iInf fun l => iInf_le A.ideals (chooseLabel j l)

def EntropyLayout.Resolves (D : EntropyLayout H G) : Prop :=
  ∀ i j, (H.state i).q ⊓ D.slots.period ≤ (G.state (D.suffix.join (i,D.index j))).q

theorem EntropyLayout.resolves_refl (H : EntropyHistory e R U) :
    (EntropyLayout.refl H).Resolves := fun _ _ => inf_le_left

theorem EntropyLayout.Resolves.trans {D : EntropyLayout H G} {E : EntropyLayout G F}
    (hd : D.Resolves) (he : E.Resolves) : (D.trans E).Resolves := by
  intro i j
  obtain ⟨⟨a,b⟩,rfl⟩ := (D.slots.join E.slots).surjective j
  simp only [EntropyLayout.trans,Equiv.trans_apply,Equiv.symm_apply_apply]
  refine le_trans ?_ (he (D.suffix.join (i,D.index a)) b)
  exact le_inf ((inf_le_inf_left _ (D.slots.period_left E.slots)).trans (hd i a))
    (inf_le_right.trans (D.slots.period_right E.slots))

structure FixedSlots (L : H.Layers) where
  ref : H.Index
  same : ∀ i, (L ref).slots = (L i).slots

omit [NumberField K] in
theorem EntropySlots.cast_data {X Y : EntropySlots K} (h : X = Y) (j : X.Tuple) :
    Y.prob (Equiv.cast (congrArg EntropySlots.Tuple h) j) = X.prob j ∧
    ∀ y, Y.mark (Equiv.cast (congrArg EntropySlots.Tuple h) j) y = X.mark j y := by
  subst Y
  exact ⟨rfl,fun _ => rfl⟩

variable {L : H.Layers} (h : FixedSlots L)

def FixedSlots.common : CommonMarks L where
  ref := h.ref
  matchCell i := Equiv.cast (congrArg EntropySlots.Tuple (h.same i))
  same i j := (EntropySlots.cast_data (h.same i) j).1
  marks i j := (EntropySlots.cast_data (h.same i) j).2

theorem FixedSlots.resolves : h.common.layout.Resolves := by
  intro i j
  change (H.state i).q ⊓ (L h.ref).slots.period ≤
    (H.state i).q ⊓ ⨅ l, chosenIdeals (L i).p (h.common.matchCell i j) l
  exact inf_le_inf_left _ ((congrArg EntropySlots.period (h.same i)).le.trans
    ((L i).slots.period_tuple (h.common.matchCell i j)))

variable {n : ℕ} (S : EntropySchedule e R U n)

theorem EntropySchedule.fixed_layout (m k : ℕ) (hm : m ≤ k) (hk : k ≤ n)
    (hb : ∀ j, m ≤ j → ∀ hj : j < k, Nonempty (FixedSlots (S.layer j (hj.trans_le hk)))) :
    ∃ D : EntropyLayout (S.history m) (S.history k), D.Resolves := by
  have hi (j : ℕ) (h₁ : m ≤ j) (h₂ : j ≤ k) :
      ∃ D : EntropyLayout (S.history m) (S.history j), D.Resolves := by
    induction j, h₁ using Nat.le_induction with
    | base => exact ⟨EntropyLayout.refl _,EntropyLayout.resolves_refl _⟩
    | succ j hj ih =>
      have hjk : j < k := h₂
      obtain ⟨D,hd⟩ := ih hjk.le
      obtain ⟨c⟩ := hb j hj hjk
      rw [S.link j (hjk.trans_le hk)]
      exact ⟨D.trans c.common.layout,hd.trans c.resolves⟩
  exact hi k hm le_rfl

end SarnakK.OrdinaryLaw
