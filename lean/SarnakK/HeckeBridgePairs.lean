module

public import SarnakK.MarkSquare
public import SarnakK.BoxMarkCounts

/-!
# Second moments against an auxiliary weight

A repeated prime in an ordered pair is counted only once in the
divisibility condition. The diagonal contributes at most one inverse
reciprocal mass after normalization. The auxiliary weight can carry a
second, independent family of primes.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.PrimeTransfer
open NumberField
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

def bandPair (p q : 𝓞 K) : Ideal (𝓞 K) :=
  if p = q then Ideal.span {p} else Ideal.span {p} * Ideal.span {q}

theorem bandPair_hit {p q : 𝓞 K}
    (hd : p ≠ q → IsCoprime (Ideal.span {p}) (Ideal.span {q})) (n : 𝓞 K) :
    markHit p n * markHit q n = if n ∈ bandPair p q then 1 else 0 := by
  by_cases h : p = q
  · subst q
    rw [markHit_mul_self]
    simp [markHit,bandPair]
  have hiff : n ∈ bandPair p q ↔ n ∈ Ideal.span {p} ∧ n ∈ Ideal.span {q} := by
    rw [bandPair,ite_eq_right h,Ideal.mul_eq_inf_of_isCoprime (hd h)]
    rfl
  by_cases hp : n ∈ Ideal.span {p} <;> by_cases hq : n ∈ Ideal.span {q} <;>
    simp [markHit,hiff,hp,hq]

theorem bandPair_bounds {p q : 𝓞 K} (hp : Prime (Ideal.span {p}))
    (hq : Prime (Ideal.span {q})) {M : ℝ} (hm : 1 ≤ M)
    (h₁ : ‖normN p‖ ≤ M) (h₂ : ‖normN q‖ ≤ M) :
    0 < (Ideal.absNorm (bandPair p q) : ℝ) ∧ (Ideal.absNorm (bandPair p q) : ℝ) ≤ M^2 := by
  have hp' : 0 < (Ideal.absNorm (Ideal.span {p}) : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp.ne_zero))
  have hq' : 0 < (Ideal.absNorm (Ideal.span {q}) : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hq.ne_zero))
  rw [normN,Complex.norm_natCast] at h₁ h₂
  unfold bandPair
  split
  · exact ⟨hp',h₁.trans (by nlinarith only [hm])⟩
  · rw [map_mul,Nat.cast_mul,sq]
    exact ⟨mul_pos hp' hq',mul_le_mul h₁ h₂ hq'.le (zero_le_one.trans hm)⟩

omit [NumberField K] in
theorem bandPair_coprime {p q r s : 𝓞 K}
    (h₁ : IsCoprime (Ideal.span {p}) (Ideal.span {r}))
    (h₂ : IsCoprime (Ideal.span {p}) (Ideal.span {s}))
    (h₃ : IsCoprime (Ideal.span {q}) (Ideal.span {r}))
    (h₄ : IsCoprime (Ideal.span {q}) (Ideal.span {s})) :
    IsCoprime (bandPair p q) (bandPair r s) := by
  unfold bandPair
  split <;> split
  · exact h₁
  · exact h₁.mul_right h₂
  · exact h₁.mul_left h₃
  · exact (h₁.mul_right h₂).mul_left (h₃.mul_right h₄)

theorem bandPair_density (P : Finset (𝓞 K)) :
    (∑ p ∈ P, ∑ q ∈ P, (Ideal.absNorm (bandPair p q) : ℝ)⁻¹) ≤
      realMass P ^ 2 + realMass P := by
  let d (p : 𝓞 K) := (Ideal.absNorm (Ideal.span {p}) : ℝ)⁻¹
  have hm : realMass P = ∑ p ∈ P, d p := by
    simp only [realMass,d,normN,Complex.norm_natCast,one_div]
  have h (p q : 𝓞 K) :
      (Ideal.absNorm (bandPair p q) : ℝ)⁻¹ ≤ d p * d q + if q = p then d p else 0 := by
    by_cases he : p = q
    · subst q
      rw [bandPair,ite_eq_left rfl,ite_eq_left rfl]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
    · rw [bandPair,ite_eq_right he,ite_eq_right (Ne.symm he),add_zero,map_mul,Nat.cast_mul,mul_inv_rev,mul_comm]
  calc
    _ ≤ ∑ p ∈ P, (d p * realMass P + d p) := by
      refine Finset.sum_le_sum fun p hp => ?_
      refine (Finset.sum_le_sum (fun q (_ : q ∈ P) => h p q)).trans_eq ?_
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hm]
      simp [hp]
    _ = _ := by rw [Finset.sum_add_distrib,← Finset.sum_mul,← hm,sq]

theorem ordered_square_formula (P : Finset (𝓞 K)) (n : 𝓞 K) :
    ‖orderedMass P 1 n‖ ^ 2 =
      ((realMass P)⁻¹)^2 * ∑ p ∈ P, ∑ q ∈ P, markHit p n * markHit q n := by
  have h : orderedMass P 1 n = (((realMass P)⁻¹ * ∑ p ∈ P, markHit p n : ℝ) : ℂ) := by
    rw [orderedMass_one_eq_weightedMark,weightedMark,Finset.mul_sum,Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : n ∈ Ideal.span {p} <;> simp [markHit,hp]
  rw [h,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    sq (∑ p ∈ P,markHit p n),Finset.sum_mul]
  simp only [Finset.mul_sum]

theorem band_square_bound (B P : Finset (𝓞 K)) (f : 𝓞 K → ℝ)
    (hm : 0 < realMass P) {C : ℝ} (hC : 0 ≤ C)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, (∑ n ∈ B, f n * (markHit p n * markHit q n)) ≤
      C * (Ideal.absNorm (bandPair p q) : ℝ)⁻¹) :
    (∑ n ∈ B, f n * ‖orderedMass P 1 n‖ ^ 2) ≤ C * (1 + (realMass P)⁻¹) := by
  have hx : ∑ n ∈ B, f n * ‖orderedMass P 1 n‖ ^ 2 =
      ((realMass P)⁻¹)^2 * ∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ B,
        f n * (markHit p n * markHit q n) := by
    have he (n : 𝓞 K) : f n * ‖orderedMass P 1 n‖ ^ 2 =
        ((realMass P)⁻¹)^2 * ∑ p ∈ P, ∑ q ∈ P, f n * (markHit p n * markHit q n) := by
      rw [ordered_square_formula,mul_left_comm (f n)]
      simp only [Finset.mul_sum]
    simp only [he]
    rw [← Finset.mul_sum, Finset.sum_comm (s := B)]
    exact congrArg (fun r => ((realMass P)⁻¹)^2 * r)
      (Finset.sum_congr rfl fun p _ => Finset.sum_comm)
  rw [hx]
  have hy : (∑ p ∈ P, ∑ q ∈ P, ∑ n ∈ B, f n * (markHit p n * markHit q n)) ≤
      C * (realMass P ^ 2 + realMass P) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (bandPair_density P) hC)
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp => Finset.sum_le_sum (hpair p hp)
  exact (mul_le_mul_of_nonneg_left hy (sq_nonneg ((realMass P)⁻¹))).trans_eq
    (by field_simp)

end SarnakK.PrimeTransfer
