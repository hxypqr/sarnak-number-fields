module

public import SarnakK.SeedQueries
public import SarnakK.HeckeBridgeGrowth
public import SarnakK.DyadicMass

/-!
# Thinning prime lists to prescribed reciprocal masses

Taking a minimal subfamily above the threshold loses at most one
atom. This allows exactly the same prime asymptotic to serve for
the pool of small factors and the variable large factor.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Seed
open Finset Filter NumberField Hecke PrimeTransfer
open scoped Classical

theorem thin_sum {α : Type} (B : Finset α) (w : α → ℝ) {t η : ℝ}
    (ht : 0 < t) (h : t ≤ ∑ x ∈ B, w x) (hη : ∀ x ∈ B, w x ≤ η) :
    ∃ S ⊆ B, t ≤ ∑ x ∈ S, w x ∧ (∑ x ∈ S, w x) ≤ t + η := by
  let A := B.powerset.filter fun S => t ≤ ∑ x ∈ S, w x
  have hA : B ∈ A := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl B),h⟩
  obtain ⟨S,hS,hmin⟩ := exists_min_image A card ⟨B,hA⟩
  obtain ⟨hs,hl⟩ := mem_filter.mp hS
  replace hs := mem_powerset.mp hs
  refine ⟨S,hs,hl,?_⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr (show S ≠ ∅ from fun he => by
    rw [he,sum_empty] at hl
    exact ht.not_ge hl)
  have hlt : (∑ y ∈ S.erase x, w y) < t := by
    by_contra! hn
    exact (card_erase_lt_of_mem hx).not_ge (hmin (S.erase x)
      (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hs),hn⟩))
  rw [← sum_erase_add _ w hx]
  exact add_le_add hlt.le (hη x (hs hx))

variable {K : Type} [Field K] [NumberField K] (A : BallSupply K)

theorem reciprocal_mass (S : Finset (𝓞 K)) :
    (∑ x ∈ S, invNorm x) = realMass S := by
  simp only [realMass,normN,Complex.norm_natCast,one_div,invNorm]

def dyadicSet (A : BallSupply K) (I : Finset ℕ) := I.biUnion fun i => A.T (2^i)

theorem dyadic_sum (I : Finset ℕ) :
    ∑ x ∈ dyadicSet A I, invNorm x = ∑ i ∈ I, realMass (A.T (2^i)) := by
  rw [reciprocal_mass,dyadicSet,dyadic_realMass _ A.inj A.bounds]

theorem reciprocal_atom (i : ℕ) (x : 𝓞 K) (hx : x ∈ A.T (2^i)) :
    invNorm x ≤ 2 / (2:ℝ)^i := by
  have hd : 1 ≤ Module.finrank ℚ K := Module.finrank_pos
  have h₂ : (2:ℝ)^i ≤ ((2:ℝ)^i) ^ Module.finrank ℚ K := by
    simpa only [pow_one] using pow_le_pow_right₀
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)) hd
  have hi := (A.bounds _ _ hx).2.1
  push_cast at hi
  have hp : 0 < (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
    exact lt_of_lt_of_le (by positivity) hi
  rw [invNorm,← one_div,div_le_div_iff₀ hp (by positivity)]
  linarith only [h₂,hi]

theorem small_pool :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
      let m := 2^n
      ∃ S ⊆ dyadicSet A (Ico m (m*m)),
        c*n ≤ ∑ x ∈ S, invNorm x ∧ (∑ x ∈ S, invNorm x) ≤ c*n+1 ∧
        ∀ x ∈ S, invNorm x ≤ 2 / (2:ℝ)^m := by
  obtain ⟨b,hb,h₀⟩ := A.dyadic_lower
  obtain ⟨N,hN⟩ := eventually_atTop.1 h₀
  have hpow : Tendsto (fun i : ℕ => (2:ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  refine ⟨b/2,by positivity,?_⟩
  filter_upwards [hpow.eventually (eventually_ge_atTop N),eventually_gt_atTop (0:ℕ)] with n hn hn'
  intro m
  have hm : 0 < m := pow_pos (by decide) _
  let B := dyadicSet A (Ico m (m*m))
  have hmass : b/2*n ≤ ∑ x ∈ B, invNorm x := by
    rw [dyadic_sum]
    calc
      _ = b * (n/2 : ℝ) := by ring
      _ ≤ b * ∑ i ∈ Ico m (m*m), 1 / ((i:ℝ)+1) :=
        mul_le_mul_of_nonneg_left (dyadic_harmonic_Ico hm n) hb.le
      _ ≤ _ := by
        rw [mul_sum]
        refine sum_le_sum fun i hi => ?_
        rw [← mul_div_assoc,mul_one]
        exact (hN i (le_trans hn (mem_Ico.mp hi).1)).2
  have hcell (x : 𝓞 K) (hx : x ∈ B) : invNorm x ≤ 2 / (2:ℝ)^m := by
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact (reciprocal_atom A i _ hx).trans (div_le_div_of_nonneg_left
      (by norm_num) (by positivity) (pow_le_pow_right₀ (by norm_num) (mem_Ico.mp hi).1))
  have hsmall : 2 / (2:ℝ)^m ≤ 1 := by
    rw [div_le_one (by positivity)]
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hm
  obtain ⟨S,hs,h₁,h₂⟩ := thin_sum B invNorm (by positivity) hmass hcell
  exact ⟨S,hs,h₁,h₂.trans (add_le_add le_rfl hsmall),fun x hx => hcell x (hs hx)⟩

end SarnakK.Seed
