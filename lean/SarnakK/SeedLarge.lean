module

public import SarnakK.SeedThin

/-!
# A reservoir for the last prime

Use a separate thinned list at each exponent i in [M,2M].
Every list has reciprocal mass at least c/(2M+1), while the whole
reservoir has bounded reciprocal mass. This remains true if many
different small-prime products select exactly the same list.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset Filter NumberField Hecke PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)

theorem succ_le_pow_two (i : ℕ) : (i : ℝ) + 1 ≤ (2:ℝ)^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.cast_succ,pow_succ]
    linarith [Nat.cast_nonneg (α := ℝ) i]

theorem large_lists :
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ i ≥ N, ∃ L ⊆ A.T (2^i),
      c / ((i:ℝ)+1) ≤ ∑ x ∈ L, invNorm x ∧
      (∑ x ∈ L, invNorm x) ≤ (c+2) / ((i:ℝ)+1) := by
  obtain ⟨c,hc,h⟩ := A.dyadic_lower
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  refine ⟨c,hc,N,fun i hi => ?_⟩
  have hm := (hN i hi).2
  rw [← reciprocal_mass] at hm
  obtain ⟨L,hs,hl,hu⟩ := thin_sum _ invNorm (by positivity) hm (reciprocal_atom A i)
  refine ⟨L,hs,hl,hu.trans ?_⟩
  rw [add_div]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num)
    (by positivity) (succ_le_pow_two i))

structure Reservoir (A : BallSupply K) (M : ℕ) (c : ℝ) where
  L : Finset (𝓞 K)
  R : ℕ → Finset (𝓞 K)
  subset : L ⊆ dyadicSet A (Icc M (2*M))
  inside : ∀ i ∈ Icc M (2*M), R i ⊆ L
  band : ∀ i ∈ Icc M (2*M), R i ⊆ A.T (2^i)
  lower : ∀ i ∈ Icc M (2*M), c / (2*(M:ℝ)+1) ≤ ∑ x ∈ R i, invNorm x
  upper : (∑ x ∈ L, invNorm x) ≤ c+2

set_option maxHeartbeats 1000000 in
theorem reservoirs :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ M : ℕ in atTop, Nonempty (Reservoir A M c) := by
  obtain ⟨c,hc,N,hN⟩ := large_lists A
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop N] with M hM
  choose! R hR hl hu using hN
  let I := Icc M (2*M)
  have hi (i : ℕ) (h : i ∈ I) : N ≤ i := hM.trans (mem_Icc.mp h).1
  have hp : Set.PairwiseDisjoint (↑I) R := by
    intro i h j hj hne
    exact Disjoint.mono (hR i (hi _ h)) (hR j (hi _ hj))
      (dyadic_pairwise A.T A.inj A.bounds I h hj hne)
  refine ⟨I.biUnion R,R,?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,h,hx⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨i,h,hR i (hi _ h) hx⟩
  · exact fun i h _ hx => mem_biUnion.mpr ⟨i,h,hx⟩
  · exact fun i h => hR i (hi _ h)
  · intro i h
    have he : (i:ℝ) ≤ 2 * (M:ℝ) := by exact_mod_cast (mem_Icc.mp h).2
    exact (div_le_div_of_nonneg_left hc.le (by positivity)
      (add_le_add he le_rfl)).trans (hl i (hi _ h))
  · rw [sum_biUnion hp]
    have hterm (i : ℕ) (h : i ∈ I) : (∑ x ∈ R i, invNorm x) ≤ (c+2)/((M:ℝ)+1) :=
      (hu i (hi _ h)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (add_le_add (Nat.cast_le.mpr (mem_Icc.mp h).1) le_rfl))
    refine (sum_le_sum hterm).trans_eq ?_
    have hcard : I.card = M+1 := by rw [show I = Icc M (2*M) by rfl,Nat.card_Icc]; omega
    rw [sum_const,nsmul_eq_mul,hcard,Nat.cast_succ,mul_div_cancel₀ _ (by positivity)]

end SarnakK.Seed
