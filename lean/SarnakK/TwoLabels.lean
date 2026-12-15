module

public import Mathlib

/-!
# Descending a polynomial relation from two labels

In the horizontal exclusion step, first clear the common denominator of the
two local phases. Pulling their difference back by multiplication by the
product of the two labels gives an integral polynomial. Its small values on
a sufficiently wide window force it to be constant. One can use a sparse
grid with spacing greater than twice the error bound, so that all values
are congruent and hence equal. This argument works in every dimension.

The second step descends through an injective substitution. The denominators
of the two inverse substitutions need only be controlled on the variables.
Bézout then clears them for the entire polynomial, with no bound on the
size of its coefficients.
-/

@[expose] public section

namespace SarnakK

open MvPolynomial

variable {σ : Type*}

/-- Integral polynomial evaluation preserves coordinatewise congruence. -/
lemma label_eval_congruent (P : MvPolynomial σ ℤ) {x y : σ → ℤ} {m : ℤ}
    (h : ∀ i, m ∣ x i - y i) : m ∣ eval x P - eval y P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, eval_X, eval_X]
    have heq : eval x p * x i - eval y p * y i =
        (eval x p - eval y p) * x i + eval y p * (x i - y i) := by ring
    rw [heq]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right (h i) _)

/-- A bounded integral polynomial on a sufficiently large congruent grid
is constant. Each coordinate needs only one more point than its degree. -/
theorem label_constant_on_grid [Finite σ] (P : MvPolynomial σ ℤ)
    (S : σ → Finset ℤ) (a : σ → ℤ) {m B : ℤ} (hgap : 2 * B < m)
    (hdeg : ∀ i, P.degreeOf i < (S i).card)
    (ha : ∀ i, a i ∈ S i)
    (hcong : ∀ i, ∀ z ∈ S i, m ∣ z - a i)
    (hbound : ∀ x : σ → ℤ, (∀ i, x i ∈ S i) → |eval x P| ≤ B) :
    P = C (eval a P) := by
  apply sub_eq_zero.mp
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ S
  · intro i
    rw [sub_eq_add_neg, ← map_neg]
    apply lt_of_le_of_lt (degreeOf_add_le i _ _)
    simpa only [degreeOf_C, max_eq_left (Nat.zero_le _)] using hdeg i
  · intro x hx
    rw [map_sub, eval_C]
    apply Int.eq_zero_of_abs_lt_dvd (label_eval_congruent P (fun i => hcong i _ (hx i)))
    have hu := abs_le.mp (hbound x hx)
    have hv := abs_le.mp (hbound a ha)
    rw [abs_lt]
    omega

/-- If the images of the variables have denominator dividing d, the image
of an arbitrary integral polynomial has denominator dividing a power of d. -/
theorem label_clear_power (inc sub : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ)
    (d : ℤ) (hd : ∀ i : σ, ∃ R, (d : MvPolynomial σ ℚ) * sub (X i) = inc R)
    (P : MvPolynomial σ ℤ) :
    ∃ k : ℕ, ∃ R, (d : MvPolynomial σ ℚ) ^ k * sub P = inc R := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, (a : MvPolynomial σ ℤ), ?_⟩
    have heq : (C a : MvPolynomial σ ℤ) = (a : MvPolynomial σ ℤ) := by
      simpa using (map_intCast (C : ℤ →+* MvPolynomial σ ℤ) a)
    rw [pow_zero, one_mul, heq, map_intCast, map_intCast]
  | add p q hp hq =>
    obtain ⟨k, R, hR⟩ := hp
    obtain ⟨l, U, hU⟩ := hq
    refine ⟨k + l, (d : MvPolynomial σ ℤ) ^ l * R + (d : MvPolynomial σ ℤ) ^ k * U, ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, map_intCast,
      ← hR, ← hU, pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨k, R, hR⟩ := hp
    obtain ⟨U, hU⟩ := hd i
    refine ⟨k + 1, R * U, ?_⟩
    rw [map_mul, map_mul, ← hR, ← hU, pow_succ]
    ring

/-- With coprime label denominators, an integral difference forces both
polynomials to be integral. The two powers need not be equal. -/
theorem label_coprime_descent (inc : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ)
    {p q : MvPolynomial σ ℚ} {m n : ℤ} {k l : ℕ} (hcop : IsCoprime m n)
    {R U D : MvPolynomial σ ℤ}
    (hR : (m : MvPolynomial σ ℚ) ^ k * p = inc R)
    (hU : (n : MvPolynomial σ ℚ) ^ l * q = inc U) (hdiff : p - q = inc D) :
    ∃ W, p = inc W ∧ q = inc (W - D) := by
  obtain ⟨u, v, hbez⟩ := (hcop.pow : IsCoprime (m ^ k) (n ^ l))
  have hbez' : (u : MvPolynomial σ ℚ) * (m : MvPolynomial σ ℚ) ^ k +
      (v : MvPolynomial σ ℚ) * (n : MvPolynomial σ ℚ) ^ l = 1 := by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_one] using
      congrArg (fun x : ℤ => (x : MvPolynomial σ ℚ)) hbez
  let V := (n : MvPolynomial σ ℤ) ^ l * D + U
  have hV : (n : MvPolynomial σ ℚ) ^ l * p = inc V := by
    unfold V
    rw [map_add, map_mul, map_pow, map_intCast, ← hdiff, ← hU]
    ring
  let W := (u : MvPolynomial σ ℤ) * R + (v : MvPolynomial σ ℤ) * V
  have hW : p = inc W := by
    unfold W
    rw [map_add, map_mul, map_mul, map_intCast, map_intCast, ← hR, ← hV]
    calc
      p = 1 * p := (one_mul p).symm
      _ = _ := by rw [← hbez']; ring
  refine ⟨W, hW, ?_⟩
  rw [map_sub, ← hW, ← hdiff]
  ring

/-- The two-label descent for the horizontal comparison. The maps left
and right substitute the inverse multiplication matrices. Their respective
denominators can be taken to be the two determinants. The common pullback
is multiplication of the argument by the product of the labels. -/
theorem twoLabel_polynomial [Finite σ]
    (left right : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ)
    (pull : MvPolynomial σ ℚ →+* MvPolynomial σ ℚ) (hinj : Function.Injective pull)
    {m n : ℤ} (hcop : IsCoprime m n)
    (hl : ∀ i : σ, ∃ R, (m : MvPolynomial σ ℚ) * left (X i) =
      MvPolynomial.map (Int.castRingHom ℚ) R)
    (hr : ∀ i : σ, ∃ R, (n : MvPolynomial σ ℚ) * right (X i) =
      MvPolynomial.map (Int.castRingHom ℚ) R)
    (P Q D : MvPolynomial σ ℤ)
    (heq : pull (left P - right Q) = MvPolynomial.map (Int.castRingHom ℚ) D)
    (S : σ → Finset ℤ) (a : σ → ℤ) {step B : ℤ} (hgap : 2 * B < step)
    (hdeg : ∀ i, D.degreeOf i < (S i).card) (ha : ∀ i, a i ∈ S i)
    (hcong : ∀ i, ∀ z ∈ S i, step ∣ z - a i)
    (hbound : ∀ x : σ → ℤ, (∀ i, x i ∈ S i) → |eval x D| ≤ B) :
    ∃ W : MvPolynomial σ ℤ,
      left P = MvPolynomial.map (Int.castRingHom ℚ) W ∧
      right Q = MvPolynomial.map (Int.castRingHom ℚ) (W - C (eval a D)) := by
  let inc : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := MvPolynomial.map (Int.castRingHom ℚ)
  have hflat := label_constant_on_grid D S a hgap hdeg ha hcong hbound
  have hdiff : left P - right Q = inc (C (eval a D)) := by
    apply hinj
    have hcast : (C (eval a D) : MvPolynomial σ ℤ) = (eval a D : MvPolynomial σ ℤ) := by
      simpa using (map_intCast (C : ℤ →+* MvPolynomial σ ℤ) (eval a D))
    exact heq.trans ((congrArg inc hflat).trans (by rw [hcast, map_intCast, map_intCast]))
  obtain ⟨k, R, hR⟩ := label_clear_power inc left m hl P
  obtain ⟨l, U, hU⟩ := label_clear_power inc right n hr Q
  exact label_coprime_descent inc hcop hR hU hdiff

end SarnakK
