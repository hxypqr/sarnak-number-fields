module

public import SarnakK.HeckeBridgeLog

/-!
# Choosing the Gram tolerance before the two ends of a band

The two possible prime windows at each index share a lower weight.
The mass of each family is bounded by a constant times the sum of the
lower weights, uniformly even when the ratio of endpoints grows.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Filter PrimeTransfer
open scoped Classical

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)

def BallSupply.bands (j : Fin 4 → ℕ → ℕ) (a : Fin 4) (i : ℕ) : Finset (𝓞 K) :=
  A.T (2 ^ j a i)

theorem BallSupply.band_budget {C F τ : ℝ} (hC : 0 < C) (hF : 0 < F) (hτ : 0 < τ) :
    ∃ D N : ℕ, 1 < D ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ n b ℓ : ℕ, N ≤ n → D*n ≤ b → 2*ℓ ≤ n →
    ∀ j : Fin 4 → ℕ → ℕ, (∀ a, ∀ i ∈ Finset.Ico n b, j a i ∈ ({i,i-ℓ} : Finset ℕ)) →
    let s := Finset.Ico n b
    let U := A.bands j
    ∃ w : ℕ → ℝ, ∃ M : ℝ, (∀ i ∈ s, 0 ≤ w i) ∧
      (∀ a, ∀ i ∈ s, 0 < realMass (U a i) ∧ realMass (U a i) ≤ 1 ∧ w i ≤ realMass (U a i)) ∧
      (∀ a, ∑ i ∈ s, realMass (U a i) ≤ M) ∧
      4 * (1 * ((C + δ * M) * F)) < (∑ i ∈ s, w i) * τ^2 := by
  obtain ⟨c,R,hc,hR,ht⟩ := A.shifted_masses
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  obtain ⟨m,hm⟩ := exists_nat_gt (16*C*F / (c*τ^2))
  have hm' : 0 < m := Nat.cast_pos.mp (lt_trans (by positivity) hm)
  let δ := τ^2 / (8*(R/c)*F)
  refine ⟨2^m,N+1,one_lt_pow₀ (by norm_num) hm'.ne',δ,by unfold δ; positivity,?_⟩
  intro n b ℓ hn hb hℓ j hj s U
  let w (i : ℕ) := c / ((i : ℝ)+1)
  let W := ∑ i ∈ s, w i
  have hw (i : ℕ) : 0 < w i := by unfold w; positivity
  have hsum : c*((m : ℝ)/2) ≤ W := by
    have hs : Finset.Ico n (2^m*n) ⊆ s := by
      intro i hi
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1,(Finset.mem_Ico.mp hi).2.trans_le hb⟩
    calc
      _ ≤ c * ∑ i ∈ Finset.Ico n (2^m*n), 1 / ((i : ℝ)+1) :=
        mul_le_mul_of_nonneg_left (dyadic_harmonic_Ico (by omega : 0 < n) m) hc.le
      _ = ∑ i ∈ Finset.Ico n (2^m*n), w i := by
        simp only [Finset.mul_sum,w,← mul_div_assoc,mul_one]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => (hw i).le)
  refine ⟨w,(R/c)*W,fun i _ => (hw i).le,?_,?_,?_⟩
  · intro a i hi
    have hni := (Finset.mem_Ico.mp hi).1
    obtain ⟨_,hl,_,hu⟩ := hN i (by omega) ℓ (hℓ.trans hni) _ (hj a i hi)
    exact ⟨(hw i).trans_le hl,hu,hl⟩
  · intro a
    unfold W
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hni := (Finset.mem_Ico.mp hi).1
    refine (hN i (by omega) ℓ (hℓ.trans hni) _ (hj a i hi)).2.2.1.trans_eq ?_
    unfold w
    field_simp
  · have h₁ : 4*C*F < W*τ^2/2 := by
      linarith only [(div_lt_iff₀ (by positivity : 0 < c*τ^2)).mp hm,
        mul_le_mul_of_nonneg_right hsum (sq_nonneg τ)]
    have h₂ : 4*(δ*((R/c)*W)*F) = W*τ^2/2 := by
      unfold δ
      field_simp <;> ring
    change 4 * (1 * ((C + δ * (R/c*W)) * F)) < W*τ^2
    linarith only [h₁,h₂]

end SarnakK.Hecke
