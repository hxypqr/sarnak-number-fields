module

public import SarnakK.AnalyticKCompletion

/-! # Absolute convergence without a zero-free hypothesis -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open Complex NumberField Filter Topology Asymptotics
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The Dedekind series converges absolutely by the linear asymptotic
for the number of integral ideals. -/
theorem ideal_count_summable (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = n}:ℂ)) s := by
  let c (n : ℕ) : ℝ := Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = n}
  have hc : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, c k) / ((n:ℝ)^(1:ℝ)))
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).congr fun n => ?_
    simp only [c, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum, Real.rpow_one]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hs' := LSeriesSummable_of_sum_norm_bigO_and_nonneg
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow hc)
    (fun n => (show 0 ≤ c n from Nat.cast_nonneg _)) zero_le_one hs
  simpa only [c,ofReal_natCast] using hs'

theorem ideal_abs_summable (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    Summable (fun J : Ideal (𝓞 K) => ‖(Ideal.absNorm J:ℂ)^(-s)‖) := by
  let S (n : ℕ) := {J : Ideal (𝓞 K) | Ideal.absNorm J = n}
  have hS : ∀ J, ∃! n, J ∈ S n := fun J => ⟨Ideal.absNorm J,rfl,fun n hn => Eq.symm hn⟩
  refine (summable_partition (fun _ => norm_nonneg _) hS).mpr ⟨fun n => ?_,?_⟩
  · let _ : Finite (S n) := Ideal.finite_setOfPred_absNorm_eq n
    let _ := Fintype.ofFinite (S n)
    exact (hasSum_fintype _).summable
  have ht := ideal_count_summable K hs
  unfold LSeriesSummable at ht
  refine ht.norm.congr fun n => ?_
  have hn (J : S n) : Ideal.absNorm J.val = n := J.property
  have h₀ : s ≠ 0 := by intro h; rw [h,zero_re] at hs; linarith
  simp_rw [hn]
  rw [tsum_const,nsmul_eq_mul,LSeries.term_of_ne_zero' h₀,Complex.cpow_neg,
    div_eq_mul_inv,norm_mul,Complex.norm_natCast]
  rfl

theorem ideal_term_summable (χ : HeckeCharacter K)
    {s : ℂ} (hs : 1 < s.re) : Summable (idealTerm χ s) := by
  refine Summable.of_norm_bounded (ideal_abs_summable K hs) fun J => ?_
  rw [idealTerm,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (coeff_norm_le_one χ J)

theorem CompletedHecke.unconditional_equation (h : CompletedHecke K) :
    NonNormEquation K := by
  intro χ hn
  obtain ⟨P,f,ε,ρ,Ξ,hP,hf,hε,hρ,hd,hg,he⟩ := h χ
  obtain rfl : ρ = none := by
    cases h : ρ with
    | none => rfl
    | some t => exact (hn t (hρ t h)).elim
  have hq := hf.scale_pos
  refine ⟨P,f,ε,P.decomplete _ Ξ,hP,hf,hε,hq,P.decomplete_entire hq hd,?_,
    P.decomplete_strip hq hg,?_⟩
  · intro s hs
    rw [InfinityType.decomplete_right hq hs (he s hs).1, completionPoles,mul_one]
    exact (ideal_term_summable χ hs).hasSum
  · intro s hs
    have hs' : 1 < (1-s).re := by rw [sub_re,one_re]; linarith
    have hl := (he (1-s) hs').2
    rw [sub_sub_cancel] at hl
    rw [InfinityType.decomplete_left hq hε hl, completionPoles,mul_one]

end SarnakK.Hecke
