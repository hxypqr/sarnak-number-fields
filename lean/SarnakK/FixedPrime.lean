module

public import SarnakK.OrbitBound
public import SarnakK.ProfileRadial
public import SarnakK.UntwistedMain
public import SarnakK.ModeSaving

/-!
# Prime-generator estimates for a fixed smooth weight

The analytic growth bound concerns only the Hecke family. All regularity
conditions on the periodized profile follow from the given weight. No
uniformity in its derivatives or the residue modulus is asserted here.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set MeasureTheory Filter SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem translationBound.mono {F : ℝ → C(AngQuot K, ℂ)} {k : ℕ} {L M : ℝ}
    (h : translationBound F k L) (hl : L ≤ M) : translationBound F k M :=
  fun t ht => ⟨(h t ht).1.trans hl, fun n u hu =>
    ((h t ht).2 n u hu).trans (div_le_div_of_nonneg_right hl (by positivity))⟩

theorem fixed_profile (τ : ↥(normOne K) →ₜ* Circle)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ translationBound (radialProfile τ W hW) k L ∧
      translationBound (CompactFourier.radialMap^[4] (radialProfile τ W hW)) k L := by
  obtain ⟨W',hW',hw',hs',h⟩ := profile_radial_iterate W hW hw hr hs 4
  obtain ⟨L,hL,hl⟩ := profile_translation τ W hW hw hr hs k
  obtain ⟨M,_,hm⟩ := profile_translation τ W' hW' hw' hr hs' k
  refine ⟨max L M,hL.trans (le_max_left _ _),hl.mono (le_max_left _ _),?_⟩
  rw [h τ]
  exact hm.mono (le_max_right _ _)

private theorem fixed_saving {A U C₀ D₀ B T₀ C L r R : ℝ}
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hC₀ : 0 ≤ C₀) (hD₀ : 1 ≤ D₀)
    (hB : 1 ≤ B) (hT : 1 ≤ T₀) (hC : 0 ≤ C) (hL : 0 ≤ L) (hr : 0 < r) (hR : 0 < R)
    (b : ℝ) (f : ℝ → ℝ) (he : ∀ Q : ℝ, 1 ≤ Q → b < r * Q ^ dK →
      f Q ≤ modeBudget A U (3/4) B T₀ C (Q ^ dK) R (D₀ * L) C₀) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ Q : ℝ in atTop,
      Real.log (Q ^ dK) / Q ^ dK * f Q ≤ c * (Q ^ dK) ^ (-(1/10) : ℝ) := by
  obtain ⟨c,hc,hbound⟩ := mode_saving hA hU hC hC₀
    (mul_nonneg (zero_le_one.trans hD₀) hL) hR 1
  have hx : Tendsto (fun Q : ℝ => Q ^ dK) atTop atTop :=
    tendsto_pow_atTop (Module.finrank_pos : 0 < dK).ne'
  refine ⟨c,hc,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),hx.eventually hbound,
    hx.eventually (eventually_ge_atTop (B * T₀)),hx.eventually (eventually_gt_atTop (b / r))]
    with Q hQ hq hbt hb
  have hcut : b < r * Q ^ dK := by
    rw [mul_comm]
    exact (div_lt_iff₀ hr).mp hb
  have hX : 1 ≤ Q ^ dK := one_le_pow₀ hQ
  exact (mul_le_mul_of_nonneg_left (he Q hQ hcut)
    (div_nonneg (Real.log_nonneg hX) (zero_le_one.trans hX))).trans
    (hq B T₀ hB hT (by simpa only [pow_one] using hbt))

set_option maxHeartbeats 1000000 in
theorem fixed_residue (H : Hypothesis K) (hc : NormAlternative K)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) {b : ℕ} (hb : 0 < b) (η : MulChar (labelRing K b) ℂ) (hη : η ≠ 1) :
    ∃ τ : ↥(normOne K) →ₜ* Circle, ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    (∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * (τ (normUnits K e) : ℂ) = 1) ∧
    (∀ i ψ, MatchesRay b (angularFamily τ i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T₀ C : ℝ}, 1 ≤ B → 1 ≤ T₀ → 0 ≤ C →
    (∀ i ψ, DiskGrowth (D i ψ) B (T₀ * (1 + (angHeight i : ℝ))) C) →
    ∀ (W : C(V, ℂ)), HasCompactSupport W → ContDiff ℝ ∞ W →
    (∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ Q : ℝ in atTop,
      Real.log (Q ^ dK) / Q ^ dK * ‖∑' p, primeWeight η W Q p‖ ≤
        c * (Q ^ dK) ^ (-(1/10) : ℝ) := by
  obtain ⟨A,U,C₀,D₀,hA,hU,hC₀,hD₀,h⟩ :=
    profile_estimate H hc (θ := 3/4) (by norm_num) hr hR
  obtain ⟨τ,χ,D,hτ,hray,he⟩ := h hb η hη
  refine ⟨τ,χ,D,hτ,hray,?_⟩
  intro B T₀ C hB hT hC hg W hW hw hs
  obtain ⟨L,hL,hl,hl'⟩ := fixed_profile τ W hW hw hr hs (diffOrder K)
  have hf := profile_smooth τ W hW hw hr (fun z hz => (hs z hz).1)
  exact fixed_saving (K := K) hA hU hC₀ hD₀ hB hT hC hL hr hR ((b:ℝ) ^ dK)
    (fun Q => ‖∑' p, primeWeight η W Q p‖)
    (fun _ hQ hcut => he hB hT hC hQ hL hcut hg W hW hs hf hl hl')

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

set_option maxHeartbeats 1000000 in
theorem fixed_untwisted (H : Hypothesis K) (hc : NormAlternative K)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    χ 1 = 1 ∧
    (∀ i ψ, MatchesRay 1 (angularFamily 1 i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T₀ C : ℝ}, 1 ≤ B → 1 ≤ T₀ → 0 ≤ C →
    (∀ i ψ, DiskGrowth (D i ψ) B (T₀ * (1 + (angHeight i : ℝ))) C) →
    ∀ (W : C(V, ℂ)) (hW : HasCompactSupport W), ContDiff ℝ ∞ W →
    (∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) →
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ Q : ℝ in atTop,
      Real.log (Q ^ dK) / Q ^ dK *
        ‖(∑' p : PrimeElement K,
            (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * W (Q⁻¹ • arch K p.val)) -
          ((Q ^ dK : ℝ) : ℂ) * mellin (radialCoeff μ 1 W hW 1) 1 /
            (Fintype.card (ClassGroup (𝓞 K)) : ℂ)‖ ≤ c * (Q ^ dK) ^ (-(1/10) : ℝ) := by
  obtain ⟨A,U,C₀,D₀,hA,hU,hC₀,hD₀,χ,D,hχ,hray,he⟩ :=
    untwisted_main μ H hc (θ := 3/4) (by norm_num) hr hR
  refine ⟨χ,D,hχ,hray,?_⟩
  intro B T₀ C hB hT hC hg W hW hw hs
  obtain ⟨L,hL,hl,hl'⟩ := fixed_profile 1 W hW hw hr hs (diffOrder K)
  have hf := profile_smooth 1 W hW hw hr (fun z hz => (hs z hz).1)
  exact fixed_saving (K := K) hA hU hC₀ hD₀ hB hT hC hL hr hR 1
    (fun Q => ‖(∑' p : PrimeElement K,
      (Real.log (Ideal.absNorm (primePlace p).asIdeal : ℝ) : ℂ) * W (Q⁻¹ • arch K p.val)) -
      ((Q ^ dK : ℝ) : ℂ) * mellin (radialCoeff μ 1 W hW 1) 1 /
        (Fintype.card (ClassGroup (𝓞 K)) : ℂ)‖)
    (fun _ hQ hcut => he hB hT hC hQ hL hcut hg W hW hs hf hl hl')

end SarnakK.Hecke
