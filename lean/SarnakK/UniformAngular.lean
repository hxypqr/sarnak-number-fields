module

public import SarnakK.ShiftedExpansion
public import SarnakK.UniformTwist
public import SarnakK.FixedPrime

/-!
# Uniform angular modulation in the nonprincipal prime sum

For a fixed weight, the constant and the threshold are chosen before
the modulus, the residue character, or the angular modulation. The
Hecke family carries the modulation while the differentiated radial
coefficients see only the compact family of compensators.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set Filter SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

theorem uniform_profile {C : ℝ} (hC : 1 ≤ C)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) (k : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ : ↥(normOne K) →ₜ* Circle,
      (∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ C * ‖u.val.val - 1‖) →
      translationBound (radialProfile τ W hW) k L ∧
      translationBound (CompactFourier.radialMap^[4] (radialProfile τ W hW)) k L := by
  obtain ⟨W',hW',hw',hs',h⟩ := profile_radial_iterate W hW hw hr hs 4
  obtain ⟨L,hL,hl⟩ := uniform_translation hC W hW hw hr hs k
  obtain ⟨M,_,hm⟩ := uniform_translation hC W' hW' hw' hr hs' k
  refine ⟨max L M,hL.trans (le_max_left _ _),fun τ ht => ⟨(hl τ ht).mono (le_max_left _ _),?_⟩⟩
  rw [h τ]
  exact (hm τ ht).mono (le_max_right _ _)

set_option maxHeartbeats 1600000 in
theorem uniform_angular (H : Hypothesis K) (hc : NormAlternative K)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    ∃ c Q₀ : ℝ, 0 ≤ c ∧ ∀ {b : ℕ}, 0 < b → ∀ η : MulChar (labelRing K b) ℂ, η ≠ 1 →
    ∀ σ : ↥(normOne K) →ₜ* Circle, ∃ τ : ↥(normOne K) →ₜ* Circle,
    ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    (∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1) ∧
    (∀ i ψ, MatchesRay b (angularFamily (σ * τ) i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T₀ Q : ℝ}, 1 ≤ B → 1 ≤ T₀ → Q₀ ≤ Q → B * T₀ ≤ (Q ^ dK) ^ m →
    (b : ℝ) ^ dK < r * Q ^ dK →
    (∀ i ψ, DiskGrowth (D i ψ) B (T₀ * (1 + (angHeight i : ℝ))) C) →
    Real.log (Q ^ dK) / Q ^ dK * ‖∑' p, shiftedWeight σ η W Q p‖ ≤
      c * (Q ^ dK) ^ (-(1/10) : ℝ) := by
  letI : MeasurableSpace (AngQuot K) := borel _
  letI : BorelSpace (AngQuot K) := ⟨rfl⟩
  let μ : Measure (AngQuot K) := Measure.haarMeasure ⊤
  letI : IsProbabilityMeasure μ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (AngQuot K)))⟩
  letI : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  obtain ⟨A,U,hA,hU,h⟩ := ray_budget (I := AngMode K) H hc (θ := 3/4) (by norm_num)
  obtain ⟨C₀,hC₀,hfin,hcard⟩ := angHeight_count μ
  obtain ⟨D₀,hD₀,hd⟩ := profile_bound μ (R := R) hr (diffOrder K)
  obtain ⟨C₁,hC₁,hcomp⟩ := compact_compensator K
  obtain ⟨L,hL,hl⟩ := uniform_profile hC₁ W hW hw hr hs (diffOrder K)
  have hcL := mul_nonneg (zero_le_one.trans hD₀) hL
  obtain ⟨c,hc',hbound⟩ := mode_saving hA hU hC hC₀ hcL hR m
  have hx : Tendsto (fun Q : ℝ => Q ^ dK) atTop atTop :=
    tendsto_pow_atTop (Module.finrank_pos : 0 < dK).ne'
  obtain ⟨Q₀,hQ₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (1 : ℝ)).and (hx.eventually hbound))
  refine ⟨c,Q₀,hc',?_⟩
  intro b hb η hη σ
  obtain ⟨τ,hτ,hphase⟩ := hcomp hb η σ
  have hhom (i : AngMode K) (t : ℝ) (ht : 0 < t) (p : 𝓞 K) (_ : p ≠ 0) :
      angularFamily (σ * τ) i (t • arch K p) = angularFamily (σ * τ) i (arch K p) := by
    simp only [angularFamily,angularLift,direction_smul ht]
  obtain ⟨χ,D,_,hray,_,he⟩ := h hb η hη (angularFamily (σ * τ))
    (fun i => angularLift_angular _) hhom (angularFamily_compatible hτ)
  refine ⟨τ,χ,D,hτ,hray,?_⟩
  intro B T₀ Q hB hT hQ' hBT hcut hg
  obtain ⟨hQ,hbudget⟩ := hQ₀ Q hQ'
  have hX : 1 ≤ Q ^ dK := one_le_pow₀ hQ
  have hq := zero_lt_one.trans_le hQ
  obtain ⟨ht,ht'⟩ := hl τ hphase
  have hf := profile_smooth τ W hW hw hr (fun z hz => (hs z hz).1)
  obtain ⟨hi,hm,hm'⟩ := hd τ W hW hs L hL hf ht ht'
  let M (i : AngMode K) := D₀ * L / (1 + (angHeight i : ℝ)) ^ diffOrder K
  have hM (i : AngMode K) : 0 ≤ M i :=
    div_nonneg hcL (by positivity)
  have hsum := radial_summable angHeight (Module.finrank ℝ V)
    (radialCoeff μ τ W hW) M hC₀ hcL hfin hcard (fun _ => le_rfl) hm
  refine le_trans (mul_le_mul_of_nonneg_left ?_
    (div_nonneg (Real.log_nonneg hX) (zero_le_one.trans hX))) (hbudget B T₀ hB hT hBT)
  refine he angHeight (Module.finrank ℝ V) (M := M)
    (T := fun i => T₀ * (1 + (angHeight i : ℝ))) hB hT hC hX hr hR hcL hC₀ hfin hcard
    (fun _ => one_le_mul_of_one_le_of_one_le hT (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    (fun _ => le_rfl) hM (fun _ => le_rfl) hcut hg (radialCoeff μ τ W hW) hi
    (radialCoeff_support μ τ W hW hs) hm hm' (shiftedWeight σ η W Q) ?_ ?_
    (fun p _ => shifted_expansion μ σ (τ := τ) hτ W hW hq hsum p)
  · refine prime_summable W hW hq _ (fun p hp => ?_)
    rw [shiftedWeight,primeWeight,hp,mul_zero,mul_zero]
  · intro p hp
    rw [shiftedWeight,primeWeight,η.map_nonunit hp,mul_zero,zero_mul,mul_zero]

end SarnakK.Hecke
