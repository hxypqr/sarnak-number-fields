module

public import SarnakK.DetectKRay

/-!
# Rational inversion of the generator matrix

Solve one grade at a time. The number of iterations is controlled
by the filtration length, independently of the number of generators.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open NumberField Malcev Hecke
open scoped Classical BigOperators

theorem SmallRat.neg {x : ℝ} {b : ℕ} (h : SmallRat b x) : SmallRat b (-x) := by
  obtain ⟨a,d,hd,ha,hd',he⟩ := h
  exact ⟨-a,d,hd,by simpa using ha,hd',by rw [mul_neg,he,Int.cast_neg]⟩

def inversePrice (s r b : ℕ) : ℕ → ℕ
  | 0 => b
  | n+1 => 1 + (b + planePrice s r (inversePrice s r b n))

theorem inversePrice_tower {s : ℕ} {u v : ℕ → ℕ} (hu : TowerBound u) (hv : TowerBound v)
    (n : ℕ) : TowerBound (fun i => inversePrice s (u i) (v i) n) := by
  induction n with
  | zero => exact hv
  | succ n ih => exact (TowerBound.const 1).add (hv.add (planePrice_tower hu ih))

namespace CentralData

variable {K : Type} [Field K] [NumberField K] {e : Coordinates K}
    {X : PolynomialSpace e} {s M r b : ℕ} (A : X.CentralData s M)

include A in
theorem inverse_grade (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    {x : X.I → ℝ} (hx : ∀ i, SmallRat (M^b) (X.columns s x i)) (n : ℕ) :
    ∀ i, X.degree i ≤ n → SmallRat (M^inversePrice s r b n) (x i) := by
  have hM : 0 < M := by omega
  induction n with
  | zero => exact fun i hi => (Nat.not_lt_of_ge hi (A.positive i)).elim
  | succ n ih =>
    intro i hi
    let v (j : X.I) := if X.degree j < X.degree i then x j else 0
    have hv (j : X.I) : SmallRat (M^inversePrice s r b n) (v j) := by
      unfold v
      split
      · exact ih j (by omega)
      exact SmallRat.zero.mono (pow_pos hM _)
    have he := A.change_columns.delta i x v (fun j hj => (ite_eq_left hj).symm)
    rw [show v i = 0 from ite_eq_right (lt_irrefl _),sub_zero] at he
    rw [← he,sub_eq_add_neg]
    refine ((hx i).add (A.columns_rat hg hr hm hv i).neg).mono ?_
    rw [inversePrice,pow_add,pow_one,pow_add]
    exact Nat.mul_le_mul_right _ hm

theorem inverse_rat (hg : X.ExactGrid) (hr : Fintype.card X.I ≤ r) (hm : 2 ≤ M)
    {y : X.I → ℝ} (hy : ∀ i, SmallRat (M^b) (y i)) (i : X.I) :
    SmallRat (M^inversePrice s r b s) (A.firstEquiv.symm y i) := by
  have he : X.columns s (A.firstEquiv.symm y) = y := A.firstEquiv.apply_symm_apply y
  exact A.inverse_grade hg hr hm (fun j => by rw [he]; exact hy j) s i (A.bound i)

end CentralData
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
