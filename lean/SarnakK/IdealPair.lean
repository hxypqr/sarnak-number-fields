module

public import SarnakK.Field

/-!
# Separation of two residue rows over a number field

Two hits in the same pair of residue classes have difference in the
product ideal. Its norm is a lower bound for the absolute norm of every
nonzero such difference. The two prime ideals can lie over the same
rational prime, and neither needs a generator.
-/

@[expose] public section
noncomputable section
namespace SarnakK
open NumberField
open scoped NumberField Classical

variable {K : Type} [Field K] [NumberField K]

theorem ideal_quotient_card (p : Ideal (𝓞 K)) [Fintype (𝓞 K ⧸ p)] :
    Fintype.card (𝓞 K ⧸ p) = Ideal.absNorm p :=
  Fintype.card_eq_nat_card

theorem prime_ideal_coprime {p q : Ideal (𝓞 K)}
    (hp : p.IsPrime) (hp0 : p ≠ ⊥) (hq : q.IsPrime) (hq0 : q ≠ ⊥) (hpq : p ≠ q) :
    IsCoprime p q := by
  have hpm : p.IsMaximal := hp.isMaximal_of_ne_bot hp0
  have hqm : q.IsMaximal := hq.isMaximal_of_ne_bot hq0
  exact Ideal.isCoprime_of_isMaximal hpq

theorem ideal_pair_separation {p q : Ideal (𝓞 K)} (hcop : IsCoprime p q)
    {x y : 𝓞 K} (hp : Ideal.Quotient.mk p x = Ideal.Quotient.mk p y)
    (hq : Ideal.Quotient.mk q x = Ideal.Quotient.mk q y)
    (hlt : Ideal.absNorm (Ideal.span {x - y}) < Ideal.absNorm p * Ideal.absNorm q) :
    x = y := by
  by_contra hne
  have hmem : x - y ∈ p * q := by
    rw [Ideal.mul_eq_inf_of_isCoprime hcop]
    exact ⟨Ideal.Quotient.eq.mp hp, Ideal.Quotient.eq.mp hq⟩
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le
    ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  have hpos : 0 < Ideal.absNorm (Ideal.span {x - y}) := by
    rw [Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact sub_ne_zero.mpr hne
  rw [map_mul] at hdiv
  exact (not_lt_of_ge (Nat.le_of_dvd hpos hdiv)) hlt

theorem ideal_pair_overlap {V : Type} [Fintype V]
    (v : V → 𝓞 K) (hv : Function.Injective v) {p q : Ideal (𝓞 K)}
    (hcop : IsCoprime p q)
    (hdiam : ∀ x y, Ideal.absNorm (Ideal.span {v x - v y}) < Ideal.absNorm p * Ideal.absNorm q)
    (a : 𝓞 K ⧸ p) (b : 𝓞 K ⧸ q) :
    (Finset.univ.filter (fun x =>
      a = Ideal.Quotient.mk p (v x) ∧ b = Ideal.Quotient.mk q (v x))).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => hv ?_
  obtain ⟨_, hpx, hqx⟩ := Finset.mem_filter.mp hx
  obtain ⟨_, hpy, hqy⟩ := Finset.mem_filter.mp hy
  exact ideal_pair_separation hcop (hpx.symm.trans hpy) (hqx.symm.trans hqy) (hdiam x y)

/-- A coordinate box of radius R has principal norms at most C R^D.
Applied to differences, this estimate is independent of the box centre. -/
theorem coordinate_norm_cap (e : Coordinates K) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 0 ≤ R → ∀ a : 𝓞 K, (∀ j, |(e a j : ℝ)| ≤ R) →
      (Ideal.absNorm (Ideal.span {a}) : ℝ) ≤ C * R ^ Module.finrank ℚ K := by
  let u (j : Fin (Module.finrank ℚ K)) := e.symm (Pi.single j 1)
  let f := ((canonicalEmbedding K).comp (algebraMap (𝓞 K) K)).toAddMonoidHom
  let B := ∑ j, ‖f (u j)‖
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(B + 1) ^ Module.finrank ℚ K, by positivity, fun R hR a ha => ?_⟩
  have hx : a = ∑ j, (e a j) • u j := by
    apply e.injective
    funext i
    simp only [map_sum, map_zsmul, Finset.sum_apply, u, AddEquiv.apply_symm_apply,
      Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero]
    simp
  have hf : ‖f a‖ ≤ (B+1) * R := by
    calc
      ‖f a‖ = ‖∑ j, (e a j) • f (u j)‖ := by
        conv_lhs => rw [hx, map_sum]
        simp only [map_zsmul]
      _ ≤ ∑ j, ‖(e a j) • f (u j)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖f (u j)‖ * R := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_zsmul ℝ, Real.norm_eq_abs, mul_comm]
        exact mul_le_mul_of_nonneg_left (ha j) (norm_nonneg _)
      _ = B * R := (Finset.sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hR
  have hnorm : (Ideal.absNorm (Ideal.span {a}) : ℝ) = (|Algebra.norm ℚ (a : K)| : ℚ) := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, ← Int.cast_abs,
      Rat.cast_intCast, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [hnorm, ← InfinitePlace.prod_eq_abs_norm, ← mul_pow]
  calc
    _ ≤ ∏ w : InfinitePlace K, ((B+1) * R) ^ w.mult := by
      refine Finset.prod_le_prod₀ (fun w _ => pow_nonneg (apply_nonneg w _) _) ?_
      intro w _
      apply pow_le_pow_left₀ (apply_nonneg w _)
      rw [← InfinitePlace.norm_embedding_eq]
      exact (norm_le_pi_norm (f a) w.embedding).trans hf
    _ = _ := by rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

end SarnakK
