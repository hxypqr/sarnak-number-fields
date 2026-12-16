module

public import SarnakK.CharBridgeHighBudget
public import SarnakK.CharBridgeResonance
public import SarnakK.CharBridgePolarSum
public import SarnakK.UniformAngular

/-! # An archimedean prime estimate uniform in the modulus, modulation and smooth profile -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set SarnakK.PrimeTransfer SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

open MeasureTheory

def PrimeProfile (W : C(V, ℂ)) (hW : HasCompactSupport W) (C L : ℝ) : Prop :=
  ∀ τ : ↥(normOne K) →ₜ* Circle,
    (∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ C * ‖u.val.val - 1‖) →
    translationBound (radialProfile τ W hW) (diffOrder K) L ∧
    translationBound (CompactFourier.radialMap^[4] (radialProfile τ W hW)) (diffOrder K) L

set_option maxHeartbeats 2200000 in
theorem high_angular (H : Hypothesis K) (hc : NormAlternative K)
    {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    ∃ A U C₀ D₀ N : ℝ, 0 ≤ A ∧ 0 ≤ U ∧ 0 ≤ C₀ ∧ 1 ≤ D₀ ∧ 1 ≤ N ∧
    ∀ {b : ℕ}, 0 < b → ∀ η : MulChar (labelRing K b) ℂ,
    ∀ σ : ↥(normOne K) →ₜ* Circle, ∀ t : ℝ, ∃ τ : ↥(normOne K) →ₜ* Circle,
    ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    (∀ x, ‖((τ⁻¹) x:ℂ)-1‖ ≤ N * ‖x.val.val-1‖) ∧
    (∀ i ψ, MatchesRay b (normMode t (angularFamily (σ * τ) i))
      ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T₀ C Q P : ℝ}, 1 ≤ B → 1 ≤ T₀ → 0 ≤ C → 1 ≤ Q → 0 < P →
    (b : ℝ) ^ dK < r * Q ^ dK →
    (∀ i ψ, DiskGrowth (D i ψ) B (T₀ * (1 + (angHeight i : ℝ))) C) →
    ¬ NearChar (polarChar σ t) (8/P) (1/4) →
    ∀ (W : C(V, ℂ)) (hW : HasCompactSupport W), ContDiff ℝ ∞ W →
    (∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R) → ∀ L : ℝ, 0 ≤ L →
    PrimeProfile W hW N L →
    ‖∑' p : PrimeElement K, archPhase σ t p.val * primeWeight η W Q p‖ ≤
      modeBudget A U (3/4) B T₀ C (Q^dK) R (D₀*L) C₀ +
        2*C₀*(Q^dK*(D₀*L)*(resonanceCost K N)^2/P^2) := by
  let : MeasurableSpace (AngQuot K) := borel _
  let : BorelSpace (AngQuot K) := ⟨rfl⟩
  let μ : Measure (AngQuot K) := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (AngQuot K)))⟩
  let : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  obtain ⟨A,U,hA,hU,h⟩ := high_budget (I := AngMode K) H hc (θ := 3/4) (by norm_num)
  obtain ⟨C₀,hC₀,hfin,hcard⟩ := angHeight_count μ
  obtain ⟨D₀,hD₀,hd⟩ := profile_bound μ (R := R) hr (diffOrder K)
  obtain ⟨C₁,hC₁,hcomp⟩ := compact_compensator K
  refine ⟨A,U,C₀,D₀,C₁,hA,hU,hC₀,hD₀,hC₁,?_⟩
  intro b hb η σ t
  obtain ⟨τ,hτ,hphase⟩ := hcomp hb η σ
  have hhom (i : AngMode K) (t : ℝ) (ht : 0 < t) (p : 𝓞 K) (_ : p ≠ 0) :
      angularFamily (σ * τ) i (t • arch K p) = angularFamily (σ * τ) i (arch K p) := by
    simp only [angularFamily,angularLift,direction_smul ht]
  obtain ⟨χ,D,hray,he⟩ := h hb η t (angularFamily (σ * τ))
    (fun i => angularLift_angular _) hhom (angularFamily_compatible hτ)
  refine ⟨τ,χ,D,hphase,hray,?_⟩
  intro B T₀ C Q P hB hT hC hQ hP hcut hg hhigh W hW hw hs L hL hl
  have hcL := mul_nonneg (zero_le_one.trans hD₀) hL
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
  refine he angHeight (Module.finrank ℝ V) (M := M)
    (T := fun i => T₀ * (1 + (angHeight i : ℝ))) hB hT hC hX hr hR hcL hC₀ hfin hcard
    (fun _ => one_le_mul_of_one_le_of_one_le hT (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    (fun _ => le_rfl) hM (fun _ => le_rfl) hcut hg (radialCoeff μ τ W hW) hi
    (radialCoeff_support μ τ W hW hs) hm hm' hP
    (high_mode_size hP (zero_le_one.trans hC₁) hphase hhigh)
    (fun p => archPhase σ t p.val * primeWeight η W Q p) ?_ ?_
    (fun p _ => polar_expansion μ t σ (τ := τ) hτ W hW hq hsum p)
  · refine prime_summable W hW hq _ (fun p hp => ?_)
    rw [primeWeight,hp,mul_zero,mul_zero]
  · intro p hp
    rw [primeWeight,η.map_nonunit hp,mul_zero,zero_mul,mul_zero]

end SarnakK.Hecke
