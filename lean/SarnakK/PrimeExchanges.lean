module

public import SarnakK.FixedPrime
public import SarnakK.PrimeBump
public import SarnakK.PrimeLimit
public import SarnakK.PrimeLower
public import SarnakK.PositiveAngular
public import SarnakK.PositiveMellin
public import SarnakK.SwapSupply

/-!
# Prime windows for two-prime exchanges

Given disk growth for the angular Hecke family, any prescribed
neighbourhood of one contains a scaled supply of prime generators
with distinct ideals. The interval for the norm can be made arbitrarily
narrow. A geometric subsequence then supplies exchanges with arbitrarily
large reciprocal mass after the sites to avoid have been fixed.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set MeasureTheory Filter Topology SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

section
variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem prime_main_ne_zero (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (h0 : ∀ z, 0 ≤ (W z).re) (h1 : 0 < (W 1).re) :
    mellin (radialCoeff μ 1 W hW 1) 1 / (Fintype.card (ClassGroup (𝓞 K)) : ℂ) ≠ 0 := by
  have hf : Continuous (radialCoeff μ 1 W hW 1) := by
    rw [radialCoeff_eq]
    exact (CompactFourier.coeff_smooth μ _ (profile_smooth 1 W hW hw hr
      (fun z hz => (hs z hz).1)) 1).continuous
  have hp := mellin_one_re_pos hf (radialCoeff_support μ 1 W hW hs 1)
    (radialCoeff_one_re_nonneg μ W hW h0) (radialCoeff_one_re_pos μ W hW h0 h1)
  apply div_ne_zero
  · intro h
    rw [h,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  · exact_mod_cast (Fintype.card_pos (α := ClassGroup (𝓞 K))).ne'

end

set_option maxHeartbeats 1200000 in
theorem prime_exchanges (H : Hypothesis K) (hc : NormAlternative K)
    {r R : ℝ} (hr : 0 < r) (hr' : r < 1) (hR : 1 < R) :
    ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    χ 1 = 1 ∧
    (∀ i ψ, MatchesRay 1 (angularFamily 1 i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T₀ C : ℝ}, 1 ≤ B → 1 ≤ T₀ → 0 ≤ C →
    (∀ i ψ, DiskGrowth (D i ψ) B (T₀ * (1 + (angHeight i : ℝ))) C) →
    ∀ U ∈ 𝓝 (1 : V), ∃ T : ℕ → Finset (𝓞 K), MitsuiLower T id atTop ∧
      (∀ n, ∀ y ∈ T n, (n : ℝ)⁻¹ • arch K y ∈ U) ∧
      (∀ n, Set.InjOn (fun y : 𝓞 K => Ideal.span ({y} : Set (𝓞 K))) ↑(T n)) ∧
      (∀ n, ∀ y ∈ T n, Prime (Ideal.span {y}) ∧
        (Ideal.absNorm (Ideal.span {y}) : ℝ) ∈ Icc (r * (n : ℝ) ^ dK) (R * (n : ℝ) ^ dK)) ∧
      ∃ Q : ℕ, 1 < Q ∧ ∀ (I E : Finset K) (M : ℝ),
        Nonempty (SwapPairs.Exchange (fun n => T (Q ^ n)) I E (R / r) M) := by
  letI : MeasurableSpace (AngQuot K) := borel _
  letI : BorelSpace (AngQuot K) := ⟨rfl⟩
  let μ : Measure (AngQuot K) := Measure.haarMeasure ⊤
  letI : IsProbabilityMeasure μ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (AngQuot K)))⟩
  letI : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  have hR' := zero_lt_one.trans hR
  obtain ⟨χ,D,hχ,hray,h⟩ := fixed_untwisted μ H hc hr hR'
  refine ⟨χ,D,hχ,hray,?_⟩
  intro B T₀ C hB hT hC hg U hU
  obtain ⟨W,hW,hw,hs,h0,h1⟩ := prime_bump hU hr' hR
  have hn (z : V) (hz : W z ≠ 0) := (hs z hz).2
  obtain ⟨c,_,he⟩ := h hB hT hC hg W hW hw hn
  let m := mellin (radialCoeff μ 1 W hW 1) 1 / (Fintype.card (ClassGroup (𝓞 K)) : ℂ)
  have hm : m ≠ 0 := prime_main_ne_zero μ W hW hw hr hn h0 h1
  let F (Q : ℝ) := ∑' p : PrimeElement K,
    (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * W (Q⁻¹ • arch K p.val)
  have hx : Tendsto (fun Q : ℝ => Q ^ dK) atTop atTop :=
    tendsto_pow_atTop (Module.finrank_pos : 0 < dK).ne'
  have hf : Tendsto (fun Q : ℝ => F Q / ((Q ^ dK : ℝ) : ℂ)) atTop (𝓝 m) := by
    refine normalized_prime_limit (F := F) hx (c := c) (δ := 1/10) (by norm_num) ?_
    filter_upwards [he] with Q hq
    change Real.log (Q ^ dK) / Q ^ dK * ‖F Q - ((Q ^ dK : ℝ) : ℂ) * m‖ ≤ _
    unfold m
    rw [← mul_div_assoc]
    exact hq
  obtain ⟨a,ha,hlo⟩ := prime_mass_lower (F := F) hx hf hm
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨T,hcount,hsub,hinj,hnorm⟩ :=
    distinct_mitsui W hW hr hn (P := id) (l := atTop) tendsto_id ha (ht.eventually hlo)
  refine ⟨T,hcount,fun n y hy => (hs _ ((mem_primeWindow W hW).mp (hsub n hy)).2.2).1,
    hinj,hnorm,?_⟩
  exact SwapPairs.geometric hcount hr hR'
    (Eventually.of_forall fun n y hy => (hnorm n y hy).2)
    (Eventually.of_forall fun n y hy => (hnorm n y hy).1)
    (Eventually.of_forall hinj)

end SarnakK.Hecke
