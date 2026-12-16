module

public import SarnakK.IdealPair

/-!
# Chebyshev bound for the joint residue alphabet of a suffix
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.RecordFit
open scoped Classical BigOperators

open NumberField

variable {K ι : Type} [Field K] [NumberField K]

omit [NumberField K] in
/-- A prime ideal containing a positive integer not exceeding N also
contains the primorial of N. This does not require that ideal to be
principal or of residue degree one. -/
theorem primorial_mem (P : Ideal (𝓞 K)) (hp : P.IsPrime)
    {N n : ℕ} (hn : 0 < n) (hle : n ≤ N) (hm : (n : 𝓞 K) ∈ P) :
    (primorial N : 𝓞 K) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact False.elim (lt_irrefl _ hn)
  | one =>
    rw [Nat.cast_one] at hm
    exact False.elim (P.notMem_of_isUnit isUnit_one hm)
  | prime p h =>
    obtain ⟨k,hk⟩ := h.dvd_primorial_iff.mpr hle
    rw [hk,Nat.cast_mul]
    exact P.mul_mem_right _ hm
  | mul a b ha hb =>
    have h₁ : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul hn.ne')
    have h₂ : 0 < b := Nat.pos_of_ne_zero (right_ne_zero_of_mul hn.ne')
    rw [Nat.cast_mul] at hm
    rcases hp.mem_or_mem hm with h|h
    · exact ha h₁ ((Nat.le_mul_of_pos_right _ h₂).trans hle) h
    · exact hb h₂ ((Nat.le_mul_of_pos_left _ h₁).trans hle) h

/-- All these labels together require at most D log(4) X nats.
For each rational prime we pay at most D times its logarithm even
when the family uses several prime ideals lying above it. -/
theorem prime_log_budget [Fintype ι] (p : ι → Ideal (𝓞 K))
    (hp : ∀ i, (p i).IsPrime) (hc : Pairwise (fun i j => IsCoprime (p i) (p j)))
    {X : ℝ} (hx : 0 ≤ X) (hs : ∀ i, 0 < Ideal.absNorm (p i))
    (hu : ∀ i, (Ideal.absNorm (p i) : ℝ) ≤ X) :
    (∑ i, Real.log (Ideal.absNorm (p i))) ≤ Module.finrank ℚ K * (Real.log 4 * X) := by
  have hprod : (∏ i, p i) = ⨅ i, p i := by
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (J := p) (s := Finset.univ)
      (fun i _ j _ hij => hc hij)
  have hspan : Ideal.span {(primorial ⌊X⌋₊ : 𝓞 K)} ≤ ∏ i, p i := by
    rw [hprod]
    exact le_iInf fun i => (Ideal.span_singleton_le_iff_mem _).mpr
      (primorial_mem (p i) (hp i) (hs i) (Nat.le_floor (hu i)) (Ideal.absNorm_mem _))
  have hd := Ideal.absNorm_dvd_absNorm_of_le hspan
  rw [map_prod,Ideal.absNorm_span_natCast,RingOfIntegers.rank] at hd
  have hle := Nat.le_of_dvd (pow_pos (primorial_pos _) _) hd
  have hpos : 0 < (∏ i, (Ideal.absNorm (p i) : ℝ)) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (hs _)
  have he := Real.log_le_log (by exact_mod_cast hpos : 0 < ((∏ i, Ideal.absNorm (p i) : ℕ) : ℝ))
    (Nat.cast_le.mpr hle)
  rw [Nat.cast_prod,Nat.cast_pow,Real.log_prod (fun i _ => (Nat.cast_pos.mpr (hs i)).ne'),
    Real.log_pow,← Chebyshev.theta_eq_log_primorial] at he
  exact he.trans (mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x hx) (by positivity))

end SarnakK.RecordFit
