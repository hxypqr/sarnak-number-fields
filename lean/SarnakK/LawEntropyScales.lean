module

public import SarnakK.LawEntropyRun

/-!
# Tracking a geometric scale on the actual histories

The scale is a function of the stage and of the state, so it can be
transported across the history identifications in the schedule.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw
open NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ} {A : EntropyState e R U}
    {B : EntropyPlan K} {n : ℕ} {H G V : EntropyHistory e R U}

def EntropyRun.Scales (F : EntropyRun A B n) (φ : ℕ → EntropyState e R U → ℝ) : Prop :=
  ∀ j (hj : j < n) (i : (F.schedule.history j).Index) (b : (B.slots j).Tuple),
    φ (j+1) ((F.schedule.layer j hj i).child b) =
      φ j ((F.schedule.history j).state i) * (B.slots j).spanSize b

def EntropyLayout.Scales (D : EntropyLayout H G) (φ ψ : EntropyState e R U → ℝ) : Prop :=
  ∀ i b, ψ (G.state (D.suffix.join (i,D.index b))) = φ (H.state i) * D.slots.spanSize b

omit [NumberField K] in
theorem EntropySlots.spanSize_join (X Y : EntropySlots K) (a : X.Tuple) (b : Y.Tuple) :
    (X.concat Y).spanSize (X.join Y (a,b)) = X.spanSize a * Y.spanSize b := by
  unfold spanSize
  rw [Fintype.prod_sum_type]
  rfl

theorem EntropyLayout.Scales.trans {D : EntropyLayout H G} {E : EntropyLayout G V}
    {φ ψ χ : EntropyState e R U → ℝ} (hD : D.Scales φ ψ) (hE : E.Scales ψ χ) :
    (D.trans E).Scales φ χ := by
  intro i j
  obtain ⟨⟨a,b⟩,rfl⟩ := (D.slots.join E.slots).surjective j
  simp only [EntropyLayout.trans,Equiv.trans_apply,Equiv.symm_apply_apply,EntropySlots.spanSize_join]
  change χ (V.state (E.suffix.join (D.suffix.join (i,D.index a),E.index b))) = _
  rw [hE,hD,mul_assoc]

theorem EntropyRun.Scales.one {F : EntropyRun A B n} {φ : ℕ → EntropyState e R U → ℝ}
    (h : F.Scales φ) (j : ℕ) (hj : j < n) :
    ∃ D : EntropyLayout (F.schedule.history j) (F.schedule.history (j+1)),
      D.Resolves ∧ D.Scales (φ j) (φ (j+1)) ∧ D.slots = B.slots j := by
  rw [F.schedule.link j hj]
  exact ⟨(F.fixed hj).common.layout,(F.fixed hj).resolves,fun i b => h j hj i b,rfl⟩

end SarnakK.OrdinaryLaw
