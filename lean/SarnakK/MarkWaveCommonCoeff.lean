module

public import SarnakK.MarkWaveLawBounds

/-!
# A common denominator for polynomial substitution

To multiply and add polynomials without growing the denominator with
every term, keep one integer scaling factor and bound the absolute
values of the resulting integer coefficients.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer.MarkWave
open MvPolynomial
open scoped Classical BigOperators

def ScaledCoeff (D A : ℕ) (x : ℚ) : Prop :=
  ∃ z : ℤ, (D:ℚ)*x = z ∧ z.natAbs ≤ A

namespace ScaledCoeff

variable {D E A B b : ℕ} {x y : ℚ}

theorem zero : ScaledCoeff D A 0 := ⟨0,by simp,by simp⟩

theorem one : ScaledCoeff 1 1 1 := ⟨1,by simp,by simp⟩

theorem of_size (hn : x.num.natAbs ≤ b) (hd : x.den ≤ b) :
    ScaledCoeff b.factorial (b.factorial*(b+1)) x := by
  obtain ⟨c,hc⟩ := Nat.dvd_factorial x.den_pos hd
  refine ⟨(c:ℤ)*x.num,?_,?_⟩
  · rw [hc,Nat.cast_mul,mul_comm (x.den:ℚ),mul_assoc,x.den_mul_eq_num,Int.cast_mul,Int.cast_natCast]
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact Nat.mul_le_mul (hc.symm ▸ Nat.le_mul_of_pos_left c x.den_pos) (hn.trans (Nat.le_succ _))

theorem size (h : ScaledCoeff D A x) (hd : 0 < D) : x.num.natAbs ≤ A ∧ x.den ≤ D := by
  obtain ⟨z,hz,ha⟩ := h
  have he : x = Rat.divInt z D := by
    rw [Rat.divInt_eq_div,Int.cast_natCast,eq_div_iff (by positivity),mul_comm,hz]
  have hv : (D:ℤ) ≠ 0 := by positivity
  rw [he]
  constructor
  · by_cases h₀ : z = 0
    · simp [h₀]
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd _ hv) h₀).trans ha
  simpa only [Int.natAbs_natCast] using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd z D) hv

theorem mul (hx : ScaledCoeff D A x) (hy : ScaledCoeff E B y) :
    ScaledCoeff (D*E) (A*B) (x*y) := by
  obtain ⟨z,hz,ha⟩ := hx
  obtain ⟨w,hw,hb⟩ := hy
  refine ⟨z*w,?_,by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb⟩
  rw [Nat.cast_mul,mul_mul_mul_comm,hz,hw,Int.cast_mul]

theorem widen (h : ScaledCoeff D A x) (c : ℕ) (ha : A*c ≤ B) :
    ScaledCoeff (D*c) B x := by
  obtain ⟨z,hz,hh⟩ := h
  refine ⟨z*c,?_,?_⟩
  · rw [Nat.cast_mul,mul_right_comm,hz,Int.cast_mul,Int.cast_natCast]
  rw [Int.natAbs_mul,Int.natAbs_natCast]
  exact (Nat.mul_le_mul_right c hh).trans ha

theorem sum {I : Type} {S : Finset I} {f : I → ℚ}
    (hs : S.card ≤ b) (hf : ∀ i ∈ S, ScaledCoeff D A (f i)) :
    ScaledCoeff D (b*A) (∑ i ∈ S, f i) := by
  choose! z hz ha using hf
  refine ⟨∑ i ∈ S, z i,?_,?_⟩
  · rw [Finset.mul_sum,Int.cast_sum]
    exact Finset.sum_congr rfl hz
  have hh : |∑ i ∈ S, z i| ≤ (b:ℤ)*A := by
    refine (Finset.abs_sum_le_sum_abs z S).trans ?_
    refine (Finset.sum_le_card_nsmul S _ (A:ℤ) ?_).trans ?_
    · intro i hi
      rw [← Int.natCast_natAbs]
      exact_mod_cast ha i hi
    rw [nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right A hs
  exact_mod_cast (show ((∑ i ∈ S, z i).natAbs:ℤ) ≤ ((b*A:ℕ):ℤ) by
    rw [Int.natCast_natAbs,Nat.cast_mul]; exact hh)

end ScaledCoeff
end SarnakK.PrimeTransfer.MarkWave
