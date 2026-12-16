module

public import SarnakK.AnalyticKSeries
public import SarnakK.CharBridgeZetaNumerator

/-!
# Recovering the Dedekind numerator from the scalar completion
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex Set Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- Only the entire right-half-plane completion for the trivial character,
with its actual (zero) infinite type, is used for all norm twists. -/
def ZetaCompletion (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ (q : ℝ) (Ξ : ℂ → ℂ), 0 < q ∧ Differentiable ℂ Ξ ∧
    ∀ s : ℂ, 1 < s.re →
      Ξ s = completedSeries (1 : HeckeCharacter K) (⟨0,0⟩ : InfinityType K) q (some 0) s

/-- The identity of the series is established before any continuation
or zero-free statement, by grouping the ideals according to norm. -/
theorem IdelicPower.series_zeta {χ : HeckeCharacter K} {t : ℝ}
    (h : IdelicPower χ t) (s : ℂ) (hs : 1 < s.re) :
    HasSum (idealTerm χ s) (dedekindZeta K (s-(t:ℂ)*I)) := by
  let u := s-(t:ℂ)*I
  have hu : 1 < u.re := by simpa [u] using hs
  have hn : u ≠ 0 := by intro he; rw [he,zero_re] at hu; linarith
  have ht : s ≠ 0 := by intro he; rw [he,zero_re] at hs; linarith
  have he (J : Ideal (𝓞 K)) : idealTerm χ s J = (Ideal.absNorm J : ℂ)^(-u) := by
    unfold idealTerm
    by_cases hJ : J = ⊥
    · rw [Ideal.absNorm_eq_zero_iff.mpr hJ,Nat.cast_zero,
        zero_cpow (neg_ne_zero.mpr ht),zero_cpow (neg_ne_zero.mpr hn),mul_zero]
    have hN : (Ideal.absNorm J : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hJ)
    rw [h.coefficient J hJ,← cpow_add _ _ hN]
    congr 1
    unfold u
    ring
  have ha := (ideal_term_summable χ hs).hasSum
  suffices (∑' J, idealTerm χ s J) = dedekindZeta K u by rw [← this]; exact ha
  rw [← (ha.tsum_fiberwise (fun J => Ideal.absNorm J)).tsum_eq]
  unfold dedekindZeta LSeries
  refine tsum_congr fun n => ?_
  have hj (J : {J : Ideal (𝓞 K) // Ideal.absNorm J = n}) : Ideal.absNorm J.val = n := J.property
  change (∑' J : {J : Ideal (𝓞 K) // Ideal.absNorm J = n}, idealTerm χ s J.val) =
    LSeries.term (fun m => (Nat.card {J : Ideal (𝓞 K) // Ideal.absNorm J = m}:ℂ)) u n
  simp_rw [he,hj]
  rw [tsum_const,nsmul_eq_mul,LSeries.term_of_ne_zero' hn,cpow_neg,div_eq_mul_inv]

/-- The reciprocal infinite profile removes the artificial polar factor
at zero. This uses the existence of an infinite place of the number field. -/
theorem trivial_profile_zero :
    (⟨0,0⟩ : InfinityType K).profile 0 = 0 := by
  let v := Classical.arbitrary (InfinitePlace K)
  refine Finset.prod_eq_zero (Finset.mem_univ v) ?_
  simp [InfinityType.factor,InfinityType.argument,InfinityType.offset,Gammaℝ,Gammaℂ]

theorem ZetaCompletion.numerator (h : ZetaCompletion K) :
    ∃ Z : ℂ → ℂ, ZetaNumerator K Z := by
  obtain ⟨q,Ξ,hq,hΞ,he⟩ := h
  let P : InfinityType K := ⟨0,0⟩
  let L := P.decomplete q Ξ
  have hd : Differentiable ℂ L := P.decomplete_entire hq hΞ
  have hz : L 0 = 0 := by
    simp [L,P,InfinityType.decomplete,trivial_profile_zero]
  have hp : IdelicPower (1 : HeckeCharacter K) 0 := by
    intro x
    rw [zero_mul,Circle.exp_zero]
    rfl
  refine ⟨dslope L 0,differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (c := 0) univ_mem).mpr hd.differentiableOn),?_⟩
  intro s hs
  have hn : s ≠ 0 := by intro he'; rw [he',zero_re] at hs; linarith
  have hL : L s = (∑' J, idealTerm (1 : HeckeCharacter K) s J) * completionPoles (some 0) s :=
    InfinityType.decomplete_right hq hs (he s hs)
  rw [dslope_of_ne _ hn,slope_def_field,hz,sub_zero,sub_zero,hL,(hp.series_zeta s hs).tsum_eq]
  simp only [completionPoles,ofReal_zero,zero_mul,add_zero,sub_zero]
  field_simp

theorem ZetaNumerator.value_one {Z : ℂ → ℂ} (h : ZetaNumerator K Z) :
    Z 1 = (dedekindZeta_residue K : ℂ) := by
  have hι : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[>] 1) (𝓝 ((1 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.continuousWithinAt
  rw [Complex.ofReal_one] at hι
  have hz : Tendsto (fun x : ℝ => ((x : ℂ) - 1) * dedekindZeta K x) (𝓝[>] 1)
      (𝓝 (dedekindZeta_residue K : ℂ)) := by
    simpa only [Complex.ofReal_sub,Complex.ofReal_one] using
      tendsto_sub_one_mul_dedekindZeta_nhdsGT K
  refine tendsto_nhds_unique (h.1.continuous.continuousAt.tendsto.comp hι) (hz.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (h.2 x hx).symm

end SarnakK.Hecke
