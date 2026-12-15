module

public import SarnakK.IdealMoment

/-!
# Divisor counts in the prime swap

The residue is uniform on a single finite quotient resolving all the
ideals. Pairwise coprimality suffices to evaluate the off-diagonal
moments. The common normalizing mass may include primes outside this
family, so we keep the actual mean in the centered estimate.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open scoped NumberField Classical BigOperators

variable {K I : Type} [Field K] [NumberField K] [Fintype I]
    {T : Ideal (𝓞 K)} (p : I → Ideal (𝓞 K)) (hp : ∀ i, T ≤ p i)

def swapMass : ℝ := ∑ i, (Ideal.absNorm (p i) : ℝ)⁻¹

def swapCount (z : 𝓞 K ⧸ T) : ℝ :=
  ∑ i, (Ideal.absNorm (p i) : ℝ)⁻¹ * idealMark (hp i) z

theorem swapMass_nonneg : 0 ≤ swapMass p := by
  unfold swapMass
  exact Finset.sum_nonneg fun _ _ => by positivity

variable [Fintype (𝓞 K ⧸ T)]

theorem swapCount_mean : (𝔼 z, swapCount p hp z) = swapMass p := by
  unfold swapCount swapMass
  rw [Finset.expect_sum_comm]
  simp only [← Finset.mul_expect, idealMark_mean, mul_one]

theorem swapCount_second (hn : ∀ i, p i ≠ ⊥)
    (hc : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    (𝔼 z, (swapCount p hp z)^2) ≤ swapMass p ^ 2 + swapMass p := by
  let a (i : I) := (Ideal.absNorm (p i) : ℝ)⁻¹
  have ha (i : I) : 0 ≤ a i := by unfold a; positivity
  have hrow (i : I) :
      (𝔼 z, idealMark (hp i) z * swapCount p hp z) ≤ swapMass p + 1 := by
    unfold swapCount
    simp only [Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    calc
      _ ≤ ∑ j, (a j + if i = j then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hr (z : 𝓞 K ⧸ T) :
            idealMark (hp i) z * (a j * idealMark (hp j) z) =
              a j * (idealMark (hp i) z * idealMark (hp j) z) :=
          mul_left_comm _ _ _
        change (𝔼 z, idealMark (hp i) z * (a j * idealMark (hp j) z)) ≤ _
        simp only [hr, ← Finset.mul_expect, idealMark_moment]
        by_cases h : i = j
        · subst j
          have hi : (Ideal.absNorm (p i) : ℝ) ≠ 0 := by
            exact_mod_cast (mt Ideal.absNorm_eq_zero_iff.mp (hn i))
          rw [sup_idem, ite_eq_left rfl]
          have he : a i * (Ideal.absNorm (p i) : ℝ) = 1 := inv_mul_cancel₀ hi
          exact he.le.trans (le_add_of_nonneg_left (ha i))
        · have ht : p i ⊔ p j = ⊤ := Ideal.isCoprime_iff_sup_eq.mp (hc h)
          rw [ht, ← Ideal.one_eq_top, map_one, Nat.cast_one, mul_one, ite_eq_right h, add_zero]
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp [a, swapMass]
  have he (z : 𝓞 K ⧸ T) :
      (swapCount p hp z)^2 = ∑ i, a i * (idealMark (hp i) z * swapCount p hp z) := by
    simp only [← mul_assoc, ← Finset.sum_mul, sq, swapCount, a]
  simp only [he]
  rw [Finset.expect_sum_comm]
  simp only [← Finset.mul_expect]
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hrow i) (ha i))).trans_eq ?_
  rw [← Finset.sum_mul]
  change swapMass p * (swapMass p + 1) = _
  ring

theorem swapCount_variance (hn : ∀ i, p i ≠ ⊥)
    (hc : Pairwise (fun i j => IsCoprime (p i) (p j))) :
    (𝔼 z, (swapCount p hp z - swapMass p)^2) ≤ swapMass p := by
  have he (z : 𝓞 K ⧸ T) :
      (swapCount p hp z - swapMass p)^2 =
        (swapCount p hp z)^2 - (2 * swapMass p) * swapCount p hp z + swapMass p ^ 2 := by
    ring
  simp only [he, Finset.expect_add_distrib, Finset.expect_sub_distrib,
    Fintype.expect_const, ← Finset.mul_expect, swapCount_mean]
  linarith only [swapCount_second p hp hn hc]

theorem swapCount_normalized_variance (hn : ∀ i, p i ≠ ⊥)
    (hc : Pairwise (fun i j => IsCoprime (p i) (p j)))
    {M : ℝ} (hM : 0 < M) (hm : swapMass p ≤ M) :
    (𝔼 z, (swapCount p hp z / M - swapMass p / M)^2) ≤ 1 / M := by
  simp only [← sub_div, div_pow, ← Finset.expect_div]
  have h := (swapCount_variance p hp hn hc).trans hm
  refine (div_le_div_of_nonneg_right h (sq_nonneg M)).trans_eq ?_
  field_simp

theorem swapCount_normalized_second (hn : ∀ i, p i ≠ ⊥)
    (hc : Pairwise (fun i j => IsCoprime (p i) (p j)))
    {M : ℝ} (hM : 0 < M) (hm : swapMass p ≤ M) :
    (𝔼 z, (swapCount p hp z / M)^2) ≤ 1 + 1 / M := by
  simp only [div_pow, ← Finset.expect_div]
  have h := (swapCount_second p hp hn hc).trans
    (add_le_add (pow_le_pow_left₀ (swapMass_nonneg p) hm 2) hm)
  refine (div_le_div_of_nonneg_right h (sq_nonneg M)).trans_eq ?_
  field_simp <;> ring

end SarnakK
