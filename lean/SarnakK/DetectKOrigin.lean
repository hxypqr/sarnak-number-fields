module

public import SarnakK.DetectKInitialPath

/-! # Returning a short-progression coefficient estimate to the origin -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer.MarkWave.OneParameter
open Lifting.Interpolation Lifting.Transport.Recurrence Polynomial
open scoped Classical BigOperators

variable {d D t M L N i j : ℕ} {P Q : Polynomial ℝ} {a : ℝ}

def originCost (d : ℕ) :=
  ∑ j ∈ Finset.range (d+1), ∑ i ∈ Finset.range (d+1-j), (i+j).choose j

private theorem origin_coeff (hd : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (he : ∀ n : ℕ, Q.eval (n:ℝ) = P.eval ((t+D*n:ℕ):ℝ) + a) (hi : 0 < i) :
    Q.coeff i = (taylor (t:ℝ) P).coeff i * (D:ℝ)^i := by
  have hs : (Q-C a).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (max_le hQ (by simp))
  have hv (n : ℕ) : (taylor (t:ℝ) P).eval ((n:ℝ)*D) = (Q-C a).eval (n:ℝ) := by
    rw [eval_sub,eval_C,he,add_sub_cancel_right,taylor_eval,Nat.cast_add,Nat.cast_mul,
      add_comm,mul_comm]
  have hw := blend_coeff hs hv i
  rw [blend_scale ((natDegree_taylor _ _).le.trans hd),coeff_sub,coeff_C,
    if_neg hi.ne',sub_zero] at hw
  exact hw.symm

private theorem origin_scale (hD : 0 < D) (hD' : D ≤ M)
    (hL : 0 < L) (hn : 0 < N) (hl : L ≤ M*N) (hi : i ≤ d)
    {x : ℝ} (hx : Near (x*(D:ℝ)^i) (M/(N:ℝ)^i)) :
    Near ((D:ℝ)^d*x) ((M:ℝ)^(d+1)/(L:ℝ)^i) := by
  have ha := hx.nat (D^(d-i))
  rw [Nat.cast_pow, mul_comm x, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hi] at ha
  apply ha.mono
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have ht : (L:ℝ) ≤ (M:ℝ)*N := by exact_mod_cast hl
  calc
    _ ≤ (M:ℝ)^(d-i)*M*((M:ℝ)*N)^i := by gcongr
    _ = (M:ℝ)^(d+1)*(N:ℝ)^i := by
      rw [mul_pow,← mul_assoc,← pow_succ,← pow_add,show d-i+1+i = d+1 by omega]

private theorem origin_translate (ht : t < L) {W x y : ℝ} (hW : 0 ≤ W)
    (hx : Near (y*x) (W/(L:ℝ)^(i+j))) (c : ℕ) :
    Near (y*((c:ℝ)*x*(-(t:ℝ))^i)) ((c:ℝ)*(W/(L:ℝ)^j)) := by
  obtain ⟨z,hz⟩ := hx
  refine ⟨(c:ℤ)*z*(-(t:ℤ))^i,?_⟩
  rw [Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_pow,Int.cast_neg,Int.cast_natCast,
    show y*((c:ℝ)*x*(-(t:ℝ))^i)-c*z*(-(t:ℝ))^i =
      c*((y*x-z)*(-(t:ℝ))^i) by ring,abs_mul,Nat.abs_cast,abs_mul,abs_pow,abs_neg,Nat.abs_cast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ W/(L:ℝ)^(i+j) * (L:ℝ)^i := by gcongr
    _ = W/(L:ℝ)^j := by
      have hL : 0 < L := Nat.zero_lt_of_lt ht
      rw [pow_add]
      field_simp

theorem restore_origin (hd : P.natDegree ≤ d) (hQ : Q.natDegree ≤ d)
    (hD : 0 < D) (hD' : D ≤ M) (ht : t < L) (hn : 0 < N) (hl : L ≤ M*N)
    (he : ∀ n : ℕ, Q.eval (n:ℝ) = P.eval ((t+D*n:ℕ):ℝ) + a)
    (hs : ∀ i, 0 < i → Near (Q.coeff i) (M/(N:ℝ)^i)) :
    ∀ j, 0 < j → j ≤ d →
      Near ((D:ℝ)^d*P.coeff j) ((originCost d*M^(d+1):ℕ)/(L:ℝ)^j) := by
  intro j hj hj'
  let R := taylor (t:ℝ) P
  have hr : R.natDegree ≤ d := (natDegree_taylor _ _).le.trans hd
  have hR : taylor (-(t:ℝ)) R = P := by
    unfold R
    rw [taylor_taylor,neg_add_cancel,taylor_zero]
  have hdeg : (hasseDeriv j R).natDegree ≤ d-j :=
    (natDegree_hasseDeriv_le _ _).trans (Nat.sub_le_sub_right hr _)
  have ha (i : ℕ) (hi : i ∈ Finset.range (d+1-j)) :
      Near ((D:ℝ)^d*(((i+j).choose j:ℝ)*R.coeff (i+j)*(-(t:ℝ))^i))
        (((i+j).choose j:ℝ)*((M:ℝ)^(d+1)/(L:ℝ)^j)) := by
    have hi' := Finset.mem_range.mp hi
    apply origin_translate ht (by positivity)
    apply origin_scale hD hD' (Nat.zero_lt_of_lt ht) hn hl (by omega)
    rw [← origin_coeff hd hQ he (by omega)]
    exact hs _ (by omega)
  have hh := Weyl.sum_near _ _ _ ha
  rw [← Finset.mul_sum,← Finset.sum_mul] at hh
  rw [← hR,taylor_coeff,eval_range hdeg,show d-j+1 = d+1-j by omega]
  simp only [hasseDeriv_coeff]
  apply hh.mono
  have hc : (∑ i ∈ Finset.range (d+1-j), (i+j).choose j) ≤ originCost d :=
    Finset.single_le_sum (f := fun j => ∑ i ∈ Finset.range (d+1-j), (i+j).choose j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj'))
  rw [Nat.cast_mul,Nat.cast_pow,mul_div_assoc,← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (by positivity)

end SarnakK.PrimeTransfer.MarkWave.OneParameter
