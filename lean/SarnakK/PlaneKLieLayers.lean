module

public import SarnakK.PlaneKLieCharts

/-!
# The inverse change of coordinates by successive layers
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke.CoordinateInverse.Lie
open Malcev PrimeTransfer PrimeTransfer.MarkWave MvPolynomial
open scoped Classical BigOperators

variable {σ : Type} {r s M D a b n : ℕ}

variable {A : Type} [CommRing A] [Algebra ℚ A] {T : Series}
    {B : StructureConstants r s M} {x y x' y' : Fin r → A}

def Agree (B : StructureConstants r s M) (n : ℕ) (x y : Fin r → A) : Prop :=
  ∀ i, B.wt i ≤ n → x i = y i

omit [CommRing A] [Algebra ℚ A] in
theorem Agree.mono (h : Agree B b x y) (hab : a ≤ b) : Agree B a x y :=
  fun i hi => h i (hi.trans hab)

theorem Agree.bracket (h : Agree B n x x') (h' : Agree B n y y') :
    Agree B (n+1) (bracket B x y) (bracket B x' y') := by
  intro i hi
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hc : B.c i j k = 0
  · simp only [hc,map_zero,zero_mul]
  have hg := B.grade _ _ _ hc
  rw [h j (by have := B.pos k; omega),h' k (by have := B.pos j; omega)]

theorem Agree.word (h : Agree B n x x') (h' : Agree B n y y') (v : Word) :
    Agree B n (v.run B x y) (v.run B x' y') := by
  induction v with
  | x => exact h
  | y => exact h'
  | comm a b ha hb => exact (ha.bracket hb).mono (Nat.le_succ _)

theorem Agree.series (h : Agree B n x x') (h' : Agree B n y y') (T : Series) :
    Agree B (n+1) (T.run B x y) (T.run B x' y') := by
  induction T with
  | zero => exact fun _ _ => rfl
  | more q a b t ih =>
    intro i hi
    simp only [Series.run,((h.word h' a).bracket (h.word h' b)) i hi,ih i hi]

theorem Agree.bch (h : Agree B n x x') (h' : Agree B n y y') (T : Series) :
    Agree B n (bch T B x y) (bch T B x' y') := by
  intro i hi
  rw [Lie.bch,Lie.bch,h i hi,h' i hi,h.series h' T i (by omega)]

omit [Algebra ℚ A] in
theorem Agree.axis (h : Agree B n x x') (k : ℕ) : Agree B n (axis x k) (axis x' k) := by
  intro i hi
  rw [Lie.axis,Lie.axis,h i hi]

theorem Agree.under_ordered (h : Agree B n x x') (T : Series) (k : ℕ) :
    Agree B n (ordered T B x k) (ordered T B x' k) := by
  induction k with
  | zero => exact fun _ _ => rfl
  | succ k ih => exact ih.bch (h.axis k) _

theorem Agree.delta (h : Agree B n x x') (T : Series) (k : ℕ) (i : Fin r) (hi : B.wt i ≤ n+1) :
    ordered T B x k i - ordered T B x' k i = if i.val < k then x i-x' i else 0 := by
  induction k with
  | zero => simp [Lie.ordered]
  | succ k ih =>
    have hc := (h.under_ordered T k).series (h.axis k) T i hi
    rw [Lie.ordered,Lie.ordered,Lie.bch,Lie.bch,hc,add_sub_add_right_eq_sub,
      add_sub_add_comm,ih,Lie.axis,Lie.axis]
    split_ifs <;> first | omega | abel

theorem solve_agree (T : Series) (B : StructureConstants r s M) (x : Fin r → A) (k : ℕ) :
    Agree B k (solve T B (toFirst T B x) k) x := by
  induction k with
  | zero => exact fun i hi => (Nat.not_lt_of_ge hi (B.pos i)).elim
  | succ k ih =>
    intro i hi
    have he := ih.delta T r i hi
    rw [ite_eq_left i.isLt] at he
    simp only [solve,Pi.sub_apply,Pi.add_apply,toFirst]
    unfold toFirst at he
    linear_combination -he

theorem second_first (T : Series) (B : StructureConstants r s M) (x : Fin r → A) :
    toSecond T B (toFirst T B x) = x :=
  funext fun i => solve_agree T B x s i (B.bound i)

end SarnakK.Hecke.CoordinateInverse.Lie
