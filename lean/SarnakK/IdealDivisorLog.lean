module

public import Mathlib

/-!
# The log-norm identity over prime ideal powers

The pair (p,k) represents the positive power p^(k+1). For each nonzero
integral ideal J, the finite row sum over the powers dividing J is log N J.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain
open scoped Classical BigOperators

abbrev PrimeIndex (K : Type) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K) × ℕ

variable {K : Type} [Field K] [NumberField K]

def powerIdeal (q : PrimeIndex K) := q.1.asIdeal ^ (q.2 + 1)
def powerLog (q : PrimeIndex K) := Real.log (Ideal.absNorm q.1.asIdeal : ℝ)
def divisorLog (J : Ideal (𝓞 K)) (q : PrimeIndex K) : ℝ :=
  if powerIdeal q ∣ J then powerLog q else 0

theorem divisorLog_nonneg (J : Ideal (𝓞 K)) (q : PrimeIndex K) :
    0 ≤ divisorLog J q := by
  unfold divisorLog powerLog
  split
  · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr
      (mt Ideal.absNorm_eq_zero_iff.mp q.1.ne_bot)))
  · exact le_rfl

theorem sum_divisorLog {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    HasSum (divisorLog J) (Real.log (Ideal.absNorm J : ℝ)) := by
  let S := (Ideal.finite_factors (show J ≠ 0 from hJ)).toFinset
  let m := fun p : HeightOneSpectrum (𝓞 K) => multiplicity p.asIdeal J
  let M := ∑ p ∈ S, m p
  have hm (p) (hp : p ∈ S) : m p ≤ M :=
    Finset.single_le_sum (f := m) (fun _ _ => Nat.zero_le _) hp
  have hd (p : HeightOneSpectrum (𝓞 K)) (n : ℕ) :
      powerIdeal (p,n) ∣ J ↔ n < m p :=
    (FiniteMultiplicity.of_prime_left p.prime (show J ≠ 0 from hJ)).pow_dvd_iff_le_multiplicity
      (k := n+1)
  have hs (p) (hp : 0 < m p) : p ∈ S := by
    have h := (hd p 0).mpr hp
    apply (Ideal.finite_factors (show J ≠ 0 from hJ)).mem_toFinset.mpr
    change p.asIdeal ∣ J
    simpa only [powerIdeal, zero_add, pow_one] using h
  have supp : Function.mulSupport (fun p : HeightOneSpectrum (𝓞 K) =>
      p.asIdeal ^ m p) ⊆ (S : Set _) := by
    intro p hp
    change p.asIdeal ^ m p ≠ 1 at hp
    apply hs p
    exact Nat.pos_of_ne_zero fun h => hp (by rw [h, pow_zero])
  have he : (∏ p ∈ S, p.asIdeal ^ m p) = J :=
    (finprod_eq_finsetProd_of_mulSupport_subset _ supp).symm.trans
      (Ideal.finprod_heightOneSpectrum_pow_multiplicity hJ)
  have hn (p : HeightOneSpectrum (𝓞 K)) : (Ideal.absNorm p.asIdeal : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot)
  have hN := congrArg (fun L => Real.log (Ideal.absNorm L : ℝ)) he
  simp only [map_prod, map_pow, Nat.cast_prod, Nat.cast_pow] at hN
  rw [Real.log_prod (fun p _ => pow_ne_zero _ (hn p))] at hN
  simp_rw [Real.log_pow] at hN
  have hsum : (∑ q ∈ S ×ˢ Finset.range M, divisorLog J q) =
      Real.log (Ideal.absNorm J : ℝ) := by
    rw [Finset.sum_product, ← hN]
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hfilter : (Finset.range M).filter (fun n => n < m p) = Finset.range (m p) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right,fun h => ⟨h.trans_le (hm p hp),h⟩⟩
    simp only [divisorLog, hd, powerLog, ← Finset.sum_filter, hfilter, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
  rw [← hsum]
  apply hasSum_sum_of_ne_finset_zero
  rintro ⟨p,n⟩ h
  have hnd : ¬ powerIdeal (p,n) ∣ J := by
    intro hdiv
    have hlt := (hd p n).mp hdiv
    have hp := hs p (lt_of_le_of_lt (Nat.zero_le _) hlt)
    exact h (Finset.mem_product.mpr ⟨hp,Finset.mem_range.mpr (hlt.trans_le (hm p hp))⟩)
  exact ite_eq_right hnd

end SarnakK.Hecke
