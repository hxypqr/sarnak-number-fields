module

public import SarnakK.SignBridgeIntegralDilation
public import SarnakK.SignBridgeIntegralPull
public import SarnakK.PrimeFibre

/-!
# Integral descent from a constant discrepancy on the double pullback
-/

@[expose] public section
noncomputable section
namespace SarnakK.Horizontal
open scoped BigOperators ComplexConjugate Classical

open NumberField OrdinaryLaw Hecke PrimeTransfer

variable {K : Type} [Field K] [NumberField K]
local notation "dK" => Module.finrank ℚ K

open MvPolynomial

local notation "J" => Fin (Module.finrank ℚ K)
local notation "V" => (Fin (Module.finrank ℚ K) → ℝ)

theorem pull_mul (e : Coordinates K) (a b : 𝓞 K) (P : MvPolynomial J ℤ) :
    pull e a (pull e b P) = pull e (b*a) P := by
  apply ext_real
  intro x
  rw [pull_eval,pull_eval,pull_eval,timeMul_mul]

theorem pull_nat (e : Coordinates K) (a : ℕ) (P : MvPolynomial J ℤ) :
    pull e (a : 𝓞 K) P = dilate a P := by
  apply ext_real
  intro x
  rw [pull_eval,timeMul_natCast,eval_dilate]

theorem pull_injective (e : Coordinates K) {a : 𝓞 K} (ha : a ≠ 0) :
    Function.Injective (pull e a) := by
  intro P Q he
  apply ext_real
  intro x
  obtain ⟨y,rfl⟩ := (timeMulEquiv e ha).surjective x
  rw [timeMulEquiv_apply,← pull_eval,← pull_eval,he]

theorem pull_descent (e : Coordinates K) {p q : 𝓞 K}
    {P Q : MvPolynomial J ℤ} {c : ℤ} (he : pull e q P - pull e p Q = C c)
    {a b : ℕ} (ha : 0 < a) (hab : Nat.Coprime a b)
    (hpa : p ∣ (a : 𝓞 K)) (hqb : q ∣ (b : 𝓞 K)) :
    ∃ R : MvPolynomial J ℤ, R.totalDegree ≤ P.totalDegree ∧ pull e p R = P := by
  obtain ⟨u,hu⟩ := hpa
  obtain ⟨v,hv⟩ := hqb
  have hu' : u ≠ 0 := by
    intro h
    apply (Nat.cast_ne_zero (R := 𝓞 K)).mpr ha.ne'
    rw [hu,h,mul_zero]
  have hcross : dilate b (pull e u P) = dilate a (pull e v (Q + C c)) := by
    have h : pull e q P = pull e p (Q + C c) := by
      rw [sub_eq_iff_eq_add] at he
      rw [he,add_comm]
      simp [pull]
    rw [← pull_nat e b,← pull_nat e a,hu,hv,pull_mul,pull_mul,
      show u*(q*v) = q*(u*v) by ring,show v*(p*u) = p*(u*v) by ring,
      ← pull_mul e (u*v) q,← pull_mul e (u*v) p,h]
  obtain ⟨R,hR,hR'⟩ := descend_dilation hab hcross
  refine ⟨R,hR.trans (pull_degree e u P),pull_injective e hu' ?_⟩
  rw [pull_mul,← hu,pull_nat,hR']

theorem pull_descent_prime (e : Coordinates K) {p q : 𝓞 K}
    (hp : Prime (Ideal.span {p})) (hq : Prime (Ideal.span {q}))
    (hneq : rationalBelow p ≠ rationalBelow q)
    {P Q : MvPolynomial J ℤ} {c : ℤ} (he : pull e q P - pull e p Q = C c) :
    ∃ R : MvPolynomial J ℤ, R.totalDegree ≤ P.totalDegree ∧ pull e p R = P := by
  obtain ⟨ha,hpa⟩ := rationalBelow_spec hp
  obtain ⟨hb,hqb⟩ := rationalBelow_spec hq
  exact pull_descent e he ha.pos ((Nat.coprime_primes ha hb).mpr hneq)
    (Ideal.mem_span_singleton.mp hpa) (Ideal.mem_span_singleton.mp hqb)

end SarnakK.Horizontal
