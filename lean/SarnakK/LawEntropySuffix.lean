module

public import SarnakK.LawEntropySchedule

/-!
# Common suffix choices

When the available cells and their probabilities are the same at a
stage for every earlier tuple, their product gives a single suffix law
independent of the prefix. The sampled windows and the words themselves
can still vary with both indices.
-/

@[expose] public section
noncomputable section
namespace SarnakK.OrdinaryLaw
open Filter MeasureTheory NumberField CellLaw
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {R : ℕ → ℝ} {U : Ultrafilter ℕ}

structure EntropySuffix (A B : EntropyHistory e R U) where
  Index : Type
  [finite : Fintype Index]
  prob : Index → ℝ
  mass : ∑ j, prob j = 1
  nonneg : ∀ j, 0 ≤ prob j
  join : A.Index × Index ≃ B.Index
  product : ∀ i j, B.prob (join (i,j)) = A.prob i * prob j

attribute [instance] EntropySuffix.finite

variable {A B C : EntropyHistory e R U}

def EntropySuffix.refl (A : EntropyHistory e R U) : EntropySuffix A A where
  Index := Unit
  prob _ := 1
  mass := by simp
  nonneg _ := zero_le_one
  join := ⟨Prod.fst,fun i => (i,()),by rintro ⟨i,⟨⟩⟩; rfl,fun _ => rfl⟩
  product _ _ := (mul_one _).symm

def EntropySuffix.trans (D : EntropySuffix A B) (E : EntropySuffix B C) :
    EntropySuffix A C where
  Index := D.Index × E.Index
  prob j := D.prob j.1 * E.prob j.2
  mass := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,E.mass,mul_one,D.mass]
  nonneg _ := mul_nonneg (D.nonneg _) (E.nonneg _)
  join := ((Equiv.prodAssoc _ _ _).symm.trans (Equiv.prodCongr D.join (Equiv.refl _))).trans
    E.join
  product i j := by
    change C.prob (E.join (D.join (i,j.1),j.2)) = _
    rw [E.product,D.product,mul_assoc]

theorem EntropySuffix.average (D : EntropySuffix A B) (f : B.Index → ℝ) :
    ∑ i, A.prob i * (∑ j, D.prob j * f (D.join (i,j))) = ∑ x, B.prob x * f x := by
  simp only [Finset.mul_sum,← mul_assoc]
  rw [← Fintype.sum_prod_type' (fun i j => A.prob i * D.prob j * f (D.join (i,j)))]
  exact Fintype.sum_equiv D.join _ _ fun x => by rw [D.product]

structure CommonCells (L : A.Layers) where
  ref : A.Index
  matchCell : ∀ i, (L ref).Child ≃ (L i).Child
  same : ∀ i j, (L i).prob (matchCell i j) = (L ref).prob j

def CommonCells.suffix {L : A.Layers} (h : CommonCells L) : EntropySuffix A (A.expand L) where
  Index := (L h.ref).Child
  prob := (L h.ref).prob
  mass := (L h.ref).law.1
  nonneg := (L h.ref).law.2
  join := {
    toFun := fun x => ⟨x.1,h.matchCell x.1 x.2⟩
    invFun := fun x => (x.1,(h.matchCell x.1).symm x.2)
    left_inv := by rintro ⟨i,j⟩; simp
    right_inv := by
      rintro ⟨i,j⟩
      exact congrArg (Sigma.mk (β := fun i => (L i).Child) i) ((h.matchCell i).apply_symm_apply j) }
  product i j := by
    change A.prob i * (L i).prob (h.matchCell i j) = _
    rw [h.same]

variable {n : ℕ} (S : EntropySchedule e R U n)

theorem EntropySchedule.suffix (m : ℕ) (hm : m ≤ n)
    (h : ∀ k, m ≤ k → ∀ hk : k < n, Nonempty (CommonCells (S.layer k hk))) :
    Nonempty (EntropySuffix (S.history m) (S.history n)) := by
  have hi (k : ℕ) (h₁ : m ≤ k) (h₂ : k ≤ n) :
      Nonempty (EntropySuffix (S.history m) (S.history k)) := by
    induction k, h₁ using Nat.le_induction with
    | base => exact ⟨EntropySuffix.refl _⟩
    | succ k hk ih =>
      have hkn : k < n := h₂
      obtain ⟨D⟩ := ih hkn.le
      obtain ⟨c⟩ := h k hk hkn
      rw [S.link k hkn]
      exact ⟨D.trans c.suffix⟩
  exact hi n hm le_rfl

end SarnakK.OrdinaryLaw
