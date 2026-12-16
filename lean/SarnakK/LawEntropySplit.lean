module

public import SarnakK.LawEntropyRelabel
public import SarnakK.LawEntropyBlock

/-!
# Replacing the nested sum of two slot types by one finite interval
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.OrdinaryLaw.EntropyGrid
open NumberField Hecke CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {A : BallSupply K} {C L : ℕ}
    {P : Source A} {G : Mesh K C L} {u : ℝ} {m n : ℕ}
    (T : Fin (m+n) → Range P G)

abbrev left (i : Fin m) := T (Fin.castAdd n i)
abbrev right (i : Fin n) := T (Fin.natAdd m i)

def splitEquiv : (slots T).Tuple ≃ (slots (left T)).Tuple × (slots (right T)).Tuple where
  toFun b := (fun i => b (Fin.castAdd n i),fun i => b (Fin.natAdd m i))
  invFun x := Fin.addCases (motive := fun i => (T i).Cell) x.1 x.2
  left_inv b := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro s
      simp only [Fin.addCases_left]
    · intro s
      simp only [Fin.addCases_right]
  right_inv x := by
    apply Prod.ext <;> funext i
    · simp only [Fin.addCases_left]
    · simp only [Fin.addCases_right]

def splitMap : SlotMap (slots T) ((slots (left T)).concat (slots (right T))) where
  index := (splitEquiv T).trans ((slots (left T)).join (slots (right T)))
  prob b := by
    rw [Equiv.trans_apply,EntropySlots.prob_join]
    symm
    unfold EntropySlots.prob tupleWeight
    exact Fin.prod_univ_add _
  mark b y := by
    rw [Equiv.trans_apply,EntropySlots.mark_join]
    symm
    unfold EntropySlots.mark
    exact Fin.prod_univ_add _
  size b := by
    rw [Equiv.trans_apply,EntropySlots.spanSize_join]
    symm
    unfold EntropySlots.spanSize
    exact Fin.prod_univ_add _
  period := by
    refine le_iInf ?_
    rintro ⟨s,j,p⟩
    cases s with
    | inl i => exact iInf_le (slots T).ideals ⟨Fin.castAdd n i,j,p⟩
    | inr i => exact iInf_le (slots T).ideals ⟨Fin.natAdd m i,j,p⟩

def Chain.split (B : Chain P G u) (a m n : ℕ) :
    SlotMap (B.block a (m+n)) ((B.block a m).concat (B.block (a+m) n)) := by
  let T := fun i : Fin (m+n) => B.slot (a+i)
  have hr : right T = fun i : Fin n => B.slot (a+m+i) := by
    funext i
    change B.slot (a+(m+i.val)) = _
    rw [Nat.add_assoc]
  change SlotMap (slots T) ((slots (left T)).concat (slots (fun i : Fin n => B.slot (a+m+i))))
  rw [← hr]
  exact splitMap T

end SarnakK.OrdinaryLaw.EntropyGrid
