module

public import SarnakK.Field

/-!
# Periodic truncations for the squarefree sieve on principal ideals

The sieve can run over all nonzero proper ideals. This avoids a separate
prime enumeration, and its tail is still controlled by the ideal zeta
series at 2. The error lemma excludes zero before testing divisibility.
-/

@[expose] public section

namespace SarnakK

open UniqueFactorizationMonoid
open scoped Classical NumberField

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem PeriodicWeight.const (z : ℂ) : PeriodicWeight (fun _ : 𝓞 K => z) :=
  ⟨1, Nat.one_pos, fun _ _ => rfl⟩

omit [NumberField K] in
theorem PeriodicWeight.mul {c d : 𝓞 K → ℂ} (hc : PeriodicWeight c) (hd : PeriodicWeight d) :
    PeriodicWeight (fun n => c n * d n) := by
  obtain ⟨p, hp, hcp⟩ := hc
  obtain ⟨q, hq, hdq⟩ := hd
  refine ⟨p * q, Nat.mul_pos hp hq, fun n z => ?_⟩
  dsimp only
  rw [Nat.cast_mul, mul_assoc, hcp, mul_left_comm (p : 𝓞 K) (q : 𝓞 K), hdq]

omit [NumberField K] in
theorem PeriodicWeight.prod {ι : Type} (s : Finset ι) (f : ι → 𝓞 K → ℂ)
    (hf : ∀ i ∈ s, PeriodicWeight (f i)) :
    PeriodicWeight (fun n => ∏ i ∈ s, f i n) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using (PeriodicWeight.const (K := K) 1)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

/-- No boundedness assumption on a periodic multiplier is needed. -/
theorem PeriodicWeight.bounded {c : 𝓞 K → ℂ} (hc : PeriodicWeight c) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ‖c n‖ ≤ M := by
  obtain ⟨d, hd, hper⟩ := hc
  let I := Ideal.span ({(d : 𝓞 K)} : Set (𝓞 K))
  have hI : I ≠ ⊥ := by
    unfold I
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hd.ne'
  have : Finite (𝓞 K ⧸ I) := (Ideal.absNorm_ne_zero_iff I).mp
    (mt Ideal.absNorm_eq_zero_iff.mp hI)
  let g (z : 𝓞 K ⧸ I) := ‖c (Quotient.out z)‖
  obtain ⟨B, hB⟩ := (Set.finite_range g).bddAbove
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n => ?_⟩
  let z := Ideal.Quotient.mk I n
  have hx : n - Quotient.out z ∈ I := Ideal.Quotient.eq.mp (Ideal.Quotient.mk_out z).symm
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hx
  have heq : c n = c (Quotient.out z) := by
    rw [sub_eq_iff_eq_add'.mp hu, hper]
  rw [heq]
  exact (hB (Set.mem_range_self z : g z ∈ Set.range g)).trans (le_max_right _ _)

/-- The indicator that none of the selected nonzero proper ideal squares
contains x. The unit and zero ideals are ignored even if included in P. -/
noncomputable def sieve (P : Finset (Ideal (𝓞 K))) (x : 𝓞 K) : ℝ :=
  if ∀ I ∈ P, I ≠ ⊥ → I ≠ 1 → x ∉ I ^ 2 then 1 else 0

omit [NumberField K] in
theorem abs_sieve_le_one (P : Finset (Ideal (𝓞 K))) (x : 𝓞 K) :
    |sieve P x| ≤ 1 := by
  unfold sieve
  split <;> simp

theorem sieve_periodic (P : Finset (Ideal (𝓞 K))) (a b : 𝓞 K) :
    PeriodicWeight (fun n => (sieve P (a * n + b) : ℂ)) := by
  let F := P.filter (fun I => I ≠ ⊥)
  let d := ∏ I ∈ F, Ideal.absNorm (I ^ 2)
  have hd : 0 < d := by
    refine Finset.prod_pos fun I hI => Nat.pos_of_ne_zero ?_
    have h0 : I ≠ 0 := (Finset.mem_filter.mp hI).2
    exact mt Ideal.absNorm_eq_zero_iff.mp (pow_ne_zero 2 h0)
  refine ⟨d, hd, fun n z => ?_⟩
  have hmem (I : Ideal (𝓞 K)) (hI : I ∈ P) (h0 : I ≠ ⊥) :
      a * (n + (d : 𝓞 K) * z) + b ∈ I ^ 2 ↔ a * n + b ∈ I ^ 2 := by
    have hdiv : Ideal.absNorm (I ^ 2) ∣ d := Finset.dvd_prod_of_mem
      (fun J : Ideal (𝓞 K) => Ideal.absNorm (J ^ 2)) (Finset.mem_filter.mpr ⟨hI, h0⟩)
    have hdi : (d : 𝓞 K) ∈ I ^ 2 := by
      obtain ⟨m, hm⟩ := hdiv
      rw [hm, Nat.cast_mul]
      exact (I ^ 2).mul_mem_right _ (Ideal.absNorm_mem _)
    rw [mul_add, add_right_comm (a * n)]
    exact (I ^ 2).add_mem_iff_left ((I ^ 2).mul_mem_left _ ((I ^ 2).mul_mem_right _ hdi))
  have hiff : (∀ I ∈ P, I ≠ ⊥ → I ≠ 1 → a * (n + (d : 𝓞 K) * z) + b ∉ I ^ 2) ↔
      (∀ I ∈ P, I ≠ ⊥ → I ≠ 1 → a * n + b ∉ I ^ 2) := by
    exact ⟨fun h I hI h0 h1 => mt (hmem I hI h0).mpr (h I hI h0 h1),
      fun h I hI h0 h1 => mt (hmem I hI h0).mp (h I hI h0 h1)⟩
  unfold sieve
  dsimp only
  by_cases h : ∀ I ∈ P, I ≠ ⊥ → I ≠ 1 → a * n + b ∉ I ^ 2
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Every discrepancy is a nonzero hit on an omitted proper ideal square.
In particular there is no exceptional term from a zero of an affine form. -/
theorem sieve_error (P : Finset (Ideal (𝓞 K))) (x : 𝓞 K)
    (h : weight .mobius x ≠ weight .liouville x * sieve P x) :
    x ≠ 0 ∧ ∃ I : Ideal (𝓞 K), I ≠ ⊥ ∧ I ≠ 1 ∧ I ∉ P ∧ x ∈ I ^ 2 := by
  have hx : x ≠ 0 := by
    rintro rfl
    simp at h
  have hspan : Ideal.span ({x} : Set (𝓞 K)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, Ne, Ideal.span_singleton_eq_bot]
    exact hx
  have hsq : Squarefree (Ideal.span ({x} : Set (𝓞 K))) ↔ (principalFactors x).Nodup :=
    squarefree_iff_nodup_normalizedFactors hspan
  by_cases hn : (principalFactors x).Nodup
  · have hs : sieve P x = 1 := by
      unfold sieve
      apply ite_eq_left
      intro I _ _ hI hmem
      apply hI
      have hd : I * I ∣ Ideal.span ({x} : Set (𝓞 K)) := by
        rw [← pow_two, Ideal.dvd_span_singleton]
        exact hmem
      rw [Ideal.one_eq_top]
      exact Ideal.isUnit_iff.mp (hsq.mpr hn I hd)
    exact (h (by rw [hs, mul_one]; simp [weight, hx, hn])).elim
  · have hns := mt hsq.mp hn
    unfold Squarefree at hns
    push Not at hns
    obtain ⟨I, hdiv, hnu⟩ := hns
    have hi : I ≠ ⊥ := by
      intro heq
      rw [heq, ← Ideal.zero_eq_bot, zero_mul, zero_dvd_iff] at hdiv
      exact hspan hdiv
    have hi' : I ≠ 1 := by
      rintro rfl
      exact hnu isUnit_one
    have hmem : x ∈ I ^ 2 := by
      rw [← Ideal.dvd_span_singleton, pow_two]
      exact hdiv
    refine ⟨hx, I, hi, hi', ?_, hmem⟩
    intro hP
    have hs : sieve P x = 0 := by
      unfold sieve
      apply ite_eq_right
      exact fun hp => hp I hP hi hi' hmem
    exact h (by rw [hs, mul_zero]; simp [weight, hx, hn])

end SarnakK
