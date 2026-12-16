module

public import SarnakK.HarmonicMarkTransfer
public import SarnakK.MitsuiScale

/-!
# Separation of prime ideals in dyadic boxes

The upper endpoint at scale i is below the lower endpoint at any
later dyadic scale, already in degree one. Hence an ideal determines
the scale, and separation of associates within each box determines
the element. Finite unions retain both properties.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open scoped NumberField BigOperators Classical

private theorem dyadic_norm_gap {d i j : ℕ} (hd : 1 ≤ d) (hij : i < j) :
    (5 / 4 : ℝ) * ((2 ^ i : ℕ) : ℝ) ^ d <
      (3 / 4 : ℝ) * ((2 ^ j : ℕ) : ℝ) ^ d := by
  have htwo : (2 : ℝ) ≤ 2 ^ d := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
  have hstep : (2 : ℝ) ^ i * 2 ≤ 2 ^ j := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hij)
  have hpow := pow_le_pow_left₀ (by positivity) hstep d
  rw [mul_pow] at hpow
  have hpos : 0 < ((2 : ℝ) ^ i) ^ d := by positivity
  have hr := (mul_le_mul_of_nonneg_left htwo hpos.le).trans hpow
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  linarith only [hr, hpos]

variable {K : Type} [Field K] [NumberField K] (T : ℕ → Finset (𝓞 K))
  (hi : ∀ n, Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K))) ↑(T n))
  (hp : ∀ n, ∀ p ∈ T n, Prime (Ideal.span {p}) ∧
    (Ideal.absNorm (Ideal.span {p}) : ℝ) ∈ Set.Icc
      (3 / 4 * (n : ℝ) ^ Module.finrank ℚ K)
      (5 / 4 * (n : ℝ) ^ Module.finrank ℚ K))

include hp in
theorem dyadic_prime (I : Finset ℕ) :
    ∀ p ∈ I.biUnion (fun i => T (2 ^ i)), Prime (Ideal.span {p}) := by
  intro p h
  obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp h
  exact (hp (2 ^ i) p hpi).1

include hi hp

theorem dyadic_ideal_unique (i j : ℕ) (p : 𝓞 K) (hpi : p ∈ T (2 ^ i))
    (q : 𝓞 K) (hqj : q ∈ T (2 ^ j)) (heq : Ideal.span {p} = Ideal.span {q}) :
    i = j ∧ p = q := by
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h₁ := (hp (2 ^ i) p hpi).2
  have h₂ := (hp (2 ^ j) q hqj).2
  rw [heq] at h₁
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact ((dyadic_norm_gap hd h).not_ge (h₂.1.trans h₁.2)).elim
    · exact h
    · exact ((dyadic_norm_gap hd h).not_ge (h₁.1.trans h₂.2)).elim
  subst j
  exact ⟨rfl, hi (2 ^ i) hpi hqj heq⟩

theorem dyadic_pairwise (I : Finset ℕ) :
    Set.PairwiseDisjoint (↑I) (fun i : ℕ => T (2 ^ i)) := by
  intro i _ j _ hij
  exact Finset.disjoint_left.mpr fun p hpi hpj =>
    hij (dyadic_ideal_unique T hi hp i j p hpi p hpj rfl).1

theorem dyadic_injOn (I : Finset ℕ) :
    Set.InjOn (fun p : 𝓞 K => Ideal.span ({p} : Set (𝓞 K)))
      ↑(I.biUnion (fun i => T (2 ^ i))) := by
  intro p hP q hQ heq
  obtain ⟨i, _, hpi⟩ := Finset.mem_biUnion.mp hP
  obtain ⟨j, _, hqj⟩ := Finset.mem_biUnion.mp hQ
  exact (dyadic_ideal_unique T hi hp i j p hpi q hqj heq).2

theorem dyadic_realMass (I : Finset ℕ) :
    realMass (I.biUnion (fun i => T (2 ^ i))) = ∑ i ∈ I, realMass (T (2 ^ i)) := by
  unfold realMass
  rw [Finset.sum_biUnion (dyadic_pairwise T hi hp I)]

theorem dyadic_ideal_disjoint (I J : Finset ℕ) (hIJ : Disjoint I J) :
    ∀ p ∈ I.biUnion (fun i => T (2 ^ i)), ∀ q ∈ J.biUnion (fun j => T (2 ^ j)),
      Ideal.span {q} ≠ Ideal.span {p} := by
  intro p hP q hQ heq
  obtain ⟨i, hiI, hpi⟩ := Finset.mem_biUnion.mp hP
  obtain ⟨j, hjJ, hqj⟩ := Finset.mem_biUnion.mp hQ
  have hij := (dyadic_ideal_unique T hi hp i j p hpi q hqj heq.symm).1
  subst j
  exact Finset.disjoint_left.mp hIJ hiI hjJ

end SarnakK.PrimeTransfer
