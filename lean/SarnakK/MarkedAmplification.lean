module

public import SarnakK.InteriorDescent
public import SarnakK.MarkedEndpoints
public import SarnakK.LevelParameters

/-!
# From a large doubly marked correlation to a single terminal box

The first family may be partitioned into narrow pieces. The second
family stays intact until the top endpoint. Its centered second moment
is required only on the bottom window.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeTransfer
open Amplification
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]
local notation "Test" => (𝓞 K → ℂ)

/-- Analytic inputs on individual tests. The bottom condition only concerns
support. A terminal estimate is needed for one prime box at a time. -/
structure LevelFamily {ι : Type} (P S : Finset (𝓞 K)) (I : Finset ι)
    (Q : ι → Finset (𝓞 K)) {J : ℕ} {B R u : ℝ} (d : Parameters J B R u)
    (F : Test) where
  W : ℕ → ℕ → Set Test
  start : R⁻¹ • F ∈ W 0 1
  support : ∀ n ≤ d.N + J, ∀ A ∈ W n 0, (Function.support A).Finite →
    testEnergy A ≤ 1 → ∀ x ∉ S, A x = 0
  terminal : ∀ n ≤ d.N, ∀ A ∈ W n J, (Function.support A).Finite →
    testEnergy A ≤ 1 → ∀ i ∈ I, totalPair P (Q i) J A < B * (d.δ ^ 2 / 2) ^ J
  step : ∀ n < d.N + J, ∀ j, 0 < j → j < J → ∀ A ∈ W n j, (Function.support A).Finite →
    testEnergy A ≤ 1 → Nonempty (RaiseTest P (W (n + 1)) j A d.t (d.δ ^ 2))

variable {ι : Type} {I : Finset ι} {Q : ι → Finset (𝓞 K)}
    (hi : I.Nonempty) (hne : ∀ i ∈ I, (Q i).Nonempty)
    (hdis : Set.PairwiseDisjoint (↑I) Q)
    (hq : ∀ q ∈ I.biUnion Q, Prime (Ideal.span {q}))
    {S : Finset (𝓞 K)} {M R u : ℝ} {J : ℕ}
    (hm : 0 ≤ M) (hr : 0 < R) (hj : 1 ≤ J)
    (hone : harmonicMoment S (fun _ => 1) ≤ M ^ 2)
    (herr : harmonicMoment S (fun n => orderedMass (I.biUnion Q) 1 n - 1) ≤ 1)
    {F : 𝓞 K → ℂ} (hf : (Function.support F).Finite) (he : testEnergy F ≤ R ^ 2)
    {d : Parameters J (2 * (M + 1)) R u}

include hi hne hdis hq hm hr hj hone herr hf he in
theorem marked_amplification {P : Finset (𝓞 K)}
    (hp : ∀ p ∈ P, Prime (Ideal.span {p}))
    (hd : ∀ p ∈ P, ∀ q ∈ I.biUnion Q, Ideal.span {q} ≠ Ideal.span {p})
    (L : LevelFamily P S I Q d F) : totalPair P (I.biUnion Q) 1 F < u := by
  have hB : 1 ≤ 2 * (M + 1) := by linarith
  have h : totalPair P (I.biUnion Q) 1 (R⁻¹ • F) < 2 * (M+1) * d.δ ^ 2 := by
    refine level_one_of_endpoints (W := L.W) hp hq hd d.t_pos d.t_le d.δ_pos d.δ_le hj d.levels
      d.steps hB d.small ?_ ?_ L.step _ L.start (finite_test_scale _ hf _)
      (energy_rescale _ hr he)
    · intro n hn A hw ha hA
      exact bottom_of_variance P _ S hm hone herr A (L.support n hn A hw ha hA) hA
    · intro n hn A hw ha hA
      exact terminal_of_pieces hi hne hdis hq P J A ha (L.terminal n hn A hw ha hA)
  rw [totalPair_scale, ← div_eq_inv_mul] at h
  exact (div_lt_div_iff_of_pos_right hr).mp (h.trans_le d.target)

include hi hne hdis hq hm hr hj hone herr hf he in
theorem marked_partition {κ : Type} {U : Finset κ} {P : κ → Finset (𝓞 K)}
    (hu : U.Nonempty) (hne' : ∀ i ∈ U, (P i).Nonempty)
    (hd' : Set.PairwiseDisjoint (↑U) P)
    (hp : ∀ p ∈ U.biUnion P, Prime (Ideal.span {p}))
    (hd : ∀ p ∈ U.biUnion P, ∀ q ∈ I.biUnion Q, Ideal.span {q} ≠ Ideal.span {p})
    (L : ∀ i ∈ U, Nonempty (LevelFamily (P i) S I Q d F)) :
    totalPair (U.biUnion P) (I.biUnion Q) 1 F < u := by
  obtain ⟨i,hi',h⟩ := select_first_total hu hne' hd' hp (I.biUnion Q) F hf
  obtain ⟨L'⟩ := L i hi'
  have sub (p : 𝓞 K) (hpi : p ∈ P i) : p ∈ U.biUnion P :=
    Finset.mem_biUnion.mpr ⟨i,hi',hpi⟩
  exact h.trans_lt (marked_amplification hi hne hdis hq hm hr hj hone herr hf he
    (fun p hpi => hp p (sub p hpi)) (fun p hpi => hd p (sub p hpi)) L')

end SarnakK.PrimeTransfer
