module

public import SarnakK.CharBridgeSift

/-! # Bounding the finite Euler correction by the modulus -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField IsDedekindDomain
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {q : Ideal (𝓞 K)}

def ramifiedSet (hq : q ≠ ⊥) := (Ideal.finite_factors (show q ≠ 0 from hq)).toFinset

theorem mem_ramifiedSet (hq : q ≠ ⊥) (p : HeightOneSpectrum (𝓞 K)) :
    p ∈ ramifiedSet hq ↔ p.asIdeal ∣ q :=
  (Ideal.finite_factors (show q ≠ 0 from hq)).mem_toFinset

theorem ramifiedSet_iff (hq : q ≠ ⊥) (J : Ideal (𝓞 K)) :
    (∀ p ∈ ramifiedSet hq, ¬ p.asIdeal ∣ J) ↔ IsCoprime J q := by
  rw [Ideal.isCoprime_iff_sup_eq]
  constructor
  · intro h
    by_contra hn
    obtain ⟨M,hM,hJM⟩ := (J ⊔ q).exists_le_maximal hn
    obtain ⟨hJ,hqM⟩ := sup_le_iff.mp hJM
    let p : HeightOneSpectrum (𝓞 K) :=
      ⟨M,hM.isPrime,fun ht => hq (bot_unique (ht ▸ hqM))⟩
    exact h p ((mem_ramifiedSet hq p).mpr (Ideal.dvd_iff_le.mpr hqM)) (Ideal.dvd_iff_le.mpr hJ)
  · intro h p hp hd
    have hle := sup_le (Ideal.dvd_iff_le.mp hd)
      (Ideal.dvd_iff_le.mp ((mem_ramifiedSet hq p).mp hp))
    exact p.isPrime.ne_top (top_le_iff.mp (h ▸ hle))

theorem ramifiedSet_cost (hq : q ≠ ⊥) : (2:ℝ)^(ramifiedSet hq).card ≤ Ideal.absNorm q := by
  let S := ramifiedSet hq
  have hdiv : (∏ p ∈ S, p.asIdeal) ∣ q := by
    refine Finset.prod_dvd_of_coprime ?_ (fun p hp => (mem_ramifiedSet hq p).mp hp)
    intro p _ r _ hp
    let _ := p.isMaximal
    let _ := r.isMaximal
    exact Ideal.isCoprime_of_isMaximal (fun e => hp (HeightOneSpectrum.ext_iff.mpr e))
  have hn := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq)
  have hle := Nat.le_of_dvd hn (map_dvd Ideal.absNorm hdiv)
  rw [map_prod] at hle
  have htwo (p : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm p.asIdeal := by
    have h₀ := mt Ideal.absNorm_eq_zero_iff.mp p.ne_bot
    have h₁ := mt Ideal.absNorm_eq_one_iff.mp p.isPrime.ne_top
    omega
  have hm : (2:ℕ)^S.card ≤ Ideal.absNorm q := by
    rw [← Finset.prod_const]
    exact (Finset.prod_le_prod (fun p _ => htwo p)).trans hle
  exact_mod_cast hm

end SarnakK.Hecke
