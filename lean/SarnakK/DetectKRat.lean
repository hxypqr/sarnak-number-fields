module

public import SarnakK.DetectKSecond

/-!
# A polynomial height bound for linear combinations over the rationals

Use products of the actual denominators. Taking a factorial of the
input height here would lose polynomial dependence on that height.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
open Lifting Interpolation
open scoped Classical BigOperators

def SmallRat (b : ℕ) (x : ℝ) :=
  ∃ a : ℤ, ∃ d : ℕ, 0 < d ∧ a.natAbs ≤ b ∧ d ≤ b ∧ (d:ℝ)*x = a

namespace SmallRat

variable {x y : ℝ} {b c d : ℕ}

theorem zero : SmallRat 1 0 := ⟨0,1,by decide,by decide,le_rfl,by simp⟩

theorem cast {q : ℚ} (hn : q.num.natAbs ≤ b) (hd : q.den ≤ b) :
    SmallRat b q :=
  ⟨q.num,q.den,q.den_pos,hn,hd,by exact_mod_cast Rat.den_mul_eq_num q⟩

theorem of_denom (hd : 0 < d) (hd' : d ≤ b) (hx : Denom d x)
    (hb : |x| ≤ c) : SmallRat (b*(c+1)) x := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨a,d,hd,?_,hd'.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),ha⟩
  have hh := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hd') hb (abs_nonneg _) (Nat.cast_nonneg _)
  rw [← abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d),← abs_mul,ha,← Int.cast_abs,← Int.natCast_natAbs] at hh
  exact (show a.natAbs ≤ b*c by exact_mod_cast hh).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

theorem rational (h : SmallRat b x) :
    ∃ q : ℚ, q.num.natAbs ≤ b ∧ q.den ≤ b ∧ x = q := by
  obtain ⟨a,d,hd,ha,hd',he⟩ := h
  have hn : (d:ℤ) ≠ 0 := by positivity
  refine ⟨Rat.divInt a d,?_,?_,?_⟩
  · by_cases hz : a = 0
    · subst a
      simp [Rat.divInt_eq_div]
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ hn) hz).trans ha
  · have hh := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd a (d:ℤ)) hn
    simpa only [Int.natAbs_natCast] using hh.trans (by simpa using hd' : (d:ℤ).natAbs ≤ b)
  rw [Rat.divInt_eq_div,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,Int.cast_natCast,
    eq_div_iff (by positivity),mul_comm,he]

theorem mono (h : SmallRat b x) (hb : b ≤ c) : SmallRat c x := by
  obtain ⟨a,d,hd,ha,hd',he⟩ := h
  exact ⟨a,d,hd,ha.trans hb,hd'.trans hb,he⟩

theorem mul (hx : SmallRat b x) (hy : SmallRat c y) :
    SmallRat (b*c) (x*y) := by
  obtain ⟨a,m,hm,ha,hm',he⟩ := hx
  obtain ⟨z,n,hn,hz,hn',hf⟩ := hy
  refine ⟨a*z,m*n,Nat.mul_pos hm hn,?_,Nat.mul_le_mul hm' hn',?_⟩
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul ha hz
  rw [Int.cast_mul,Nat.cast_mul,← he,← hf]
  ring

theorem add (hx : SmallRat b x) (hy : SmallRat c y) :
    SmallRat (2*(b*c)) (x+y) := by
  obtain ⟨a,m,hm,ha,hm',he⟩ := hx
  obtain ⟨z,n,hn,hz,hn',hf⟩ := hy
  refine ⟨a*n + m*z,m*n,Nat.mul_pos hm hn,?_,(Nat.mul_le_mul hm' hn').trans
    (Nat.le_mul_of_pos_left _ (by decide)),?_⟩
  · refine (Int.natAbs_add_le _ _).trans ?_
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,two_mul]
    exact Nat.add_le_add (Nat.mul_le_mul ha hn') (Nat.mul_le_mul hm' hz)
  rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,Nat.cast_mul,
    ← he,← hf]
  ring

theorem sum {I : Type} (S : Finset I) {f : I → ℝ}
    (h : ∀ i, SmallRat b (f i)) :
    SmallRat ((2*b)^S.card) (∑ i ∈ S, f i) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.card_empty,pow_zero,Finset.sum_empty]; exact zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi,pow_succ',mul_assoc]
    exact (h i).add ih

end SmallRat
end SarnakK.PrimeTransfer.MarkWave.PolynomialSpace
