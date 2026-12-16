module

public import SarnakK.PlaneKLieLayers

/-!
# Bijection of first- and second-kind coordinates
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

variable {A : Type} [CommRing A] [Algebra ℚ A]
    (T : Series) (B : StructureConstants r s M)

theorem first_agree (x : Fin r → A) (k : ℕ) :
    Agree B k (toFirst T B (solve T B x k)) x := by
  induction k with
  | zero => exact fun i hi => (Nat.not_lt_of_ge hi (B.pos i)).elim
  | succ k ih =>
    have ha : Agree B k (solve T B x (k+1)) (solve T B x k) := by
      intro i hi
      simp only [solve,Pi.sub_apply,Pi.add_apply,ih i hi,add_sub_cancel_right]
    intro i hi
    have he := ha.delta T r i hi
    rw [ite_eq_left i.isLt] at he
    change toFirst T B (solve T B x (k+1)) i - toFirst T B (solve T B x k) i = _ at he
    have hz : solve T B x (k+1) i = solve T B x k i + x i - toFirst T B (solve T B x k) i := rfl
    rw [hz] at he
    linear_combination he

theorem first_second (x : Fin r → A) : toFirst T B (toSecond T B x) = x :=
  funext fun i => first_agree T B x s i (B.bound i)

def changeBasis : (Fin r → A) ≃ (Fin r → A) :=
  ⟨toFirst T B,toSecond T B,second_first T B,first_second T B⟩

theorem Word.run_zero (v : Word) : v.run B (0 : Fin r → A) 0 = 0 := by
  induction v with
  | x | y => rfl
  | comm a b ha hb =>
    funext i
    simp only [run,ha,hb,bracket,Pi.zero_apply,mul_zero,Finset.sum_const_zero]

theorem Series.run_zero : T.run B (0 : Fin r → A) 0 = 0 := by
  induction T with
  | zero => rfl
  | more q a b t ih =>
    funext i
    simp only [run,a.run_zero,b.run_zero,ih,bracket,Pi.zero_apply,mul_zero,
      Finset.sum_const_zero,add_zero]

theorem first_zero : toFirst T B (0 : Fin r → A) = 0 := by
  suffices h : ∀ k, ordered T B (0 : Fin r → A) k = 0 from h _
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    have h : axis (0 : Fin r → A) k = 0 := by funext i; simp [axis]
    funext i
    simp only [ordered,ih,h,bch,Series.run_zero,Pi.zero_apply,add_zero]

theorem second_zero : toSecond T B (0 : Fin r → A) = 0 := by
  apply (changeBasis (A:=A) T B).injective
  exact (first_second T B 0).trans (first_zero T B).symm

theorem second_layer {x : Fin r → A} (h : ∀ i, B.wt i < n → x i = 0) :
    ∀ i, B.wt i < n → toSecond T B x i = 0 := by
  have h₁ : Agree B (n-1) x 0 := fun i hi => h i (by have := B.pos i; omega)
  suffices h₂ : ∀ k, Agree B (n-1) (solve T B x k) 0 from fun i hi => h₂ s i (by omega)
  intro k
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih =>
    intro i hi
    have he := ih.under_ordered T r i hi
    change toFirst T B (solve T B x k) i = toFirst T B 0 i at he
    rw [first_zero] at he
    simp only [solve,Pi.add_apply,Pi.sub_apply,h₁ i hi,ih i hi,he,Pi.zero_apply,add_zero,sub_zero]

end SarnakK.Hecke.CoordinateInverse.Lie
