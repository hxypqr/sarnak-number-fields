module

public import SarnakK.KaiKCramerDivisors
public import SarnakK.KaiKCramerExpand

/-!
# A reciprocal norm estimate for the omitted terms

Each rational prime has at most the field degree many prime ideals
above it and its value is a lower bound for all their norms.
-/

@[expose] public section
noncomputable section
namespace SarnakK.PrimeClasses.Kai.Cramer
open NumberField Filter PrimeTransfer
open scoped Classical BigOperators

variable {K : Type} [Field K] [NumberField K] {p Q N : ℕ}
local notation "dK" => Module.finrank ℚ K

def reciprocal (I : Ideal (𝓞 K)) : ℝ := (I.absNorm:ℝ)⁻¹

theorem reciprocal_above (hp : p.Prime) :
    (∑ I ∈ above K p, reciprocal I) ≤ (dK:ℝ) / p := by
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  calc
    _ ≤ ∑ _ ∈ above K p, (p:ℝ)⁻¹ :=
      Finset.sum_le_sum fun _ hi => inv_anti₀ hpos (Nat.cast_le.mpr (above_norm hp hi).1)
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (above_card hp)) (by positivity)

theorem reciprocal_stratum (K : Type) [Field K] [NumberField K] :
    ∃ b : ℕ, ∀ᶠ N : ℕ in atTop, ∀ Q ≤ N, ∀ k : ℕ,
      stratum (primes K Q) k reciprocal ≤ (2:ℝ)⁻¹^k * Real.log (N:ℝ)^b := by
  obtain ⟨b,hb⟩ := sieve_exp_polylog (Module.finrank ℚ K)
  refine ⟨b,?_⟩
  filter_upwards [hb] with N hN Q hQ k
  refine (stratum_bound _ _ _ (fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hd : (below Q : Set ℕ).PairwiseDisjoint (above K) :=
    fun _ hp _ hq hne => above_disjoint (mem_below.mp hp).1 (mem_below.mp hq).1 hne
  rw [primes,Finset.sum_biUnion hd]
  exact hN (below Q) (fun _ hp => ⟨(mem_below.mp hp).1,(mem_below.mp hp).2.trans hQ⟩)
    (fun p => ∑ I ∈ above K p, reciprocal I) (fun _ hp => reciprocal_above (mem_below.mp hp).1)

theorem divisor_density (e : Coordinates K) {I : Ideal (𝓞 K)}
    (hi : 0 < I.absNorm) (hn : I.absNorm ≤ N) :
    (∑ x ∈ centredBox e N, if I ∣ Ideal.span {x} then (1:ℝ) else 0) ≤
      ((centredBox e N).card:ℝ) * (2:ℝ)^dK * reciprocal I := by
  let m := 2*N+1
  let z := centredOffset e N
  have hB : centredBox e N = (cube e m).image (fun x => z+x) := by
    unfold centredBox translateWindow centredSide
    simp only [Nat.floor_natCast,add_comm _ (centredOffset e N)]
    rfl
  have hc : (centredBox e N).card = m^dK := by
    rw [hB,Finset.card_image_of_injective _ (add_right_injective z),card_cube]
  have ht := (box_residue_count e I (mt Ideal.absNorm_eq_zero_iff.mpr hi.ne') z m).2
  have ha : I.absNorm * ((centredBox e N).filter fun x => x ∈ I).card ≤ m^dK * 2^dK := by
    rw [hB,← mul_pow]
    exact ht.trans (Nat.pow_le_pow_left (by unfold m; omega) _)
  simp only [Ideal.dvd_span_singleton,Finset.sum_boole,reciprocal,hc]
  rw [mul_comm _ ((I.absNorm:ℝ)⁻¹),le_inv_mul_iff₀ (Nat.cast_pos.mpr hi)]
  exact_mod_cast ha

end SarnakK.PrimeClasses.Kai.Cramer
