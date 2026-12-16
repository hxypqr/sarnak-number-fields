module

public import SarnakK.UniformAngular

/-! # Arbitrarily many radial and angular derivatives for a fixed smooth profile -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K

theorem uniform_radial_profile {C : ℝ} (hC : 1 ≤ C)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (k n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ : ↥(normOne K) →ₜ* Circle,
      (∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ C * ‖u.val.val - 1‖) →
      ∀ j ≤ n, translationBound (CompactFourier.radialMap^[j] (radialProfile τ W hW)) k L := by
  induction n with
  | zero =>
    obtain ⟨L,hL,hl⟩ := uniform_translation hC W hW hw hr hs k
    refine ⟨L,hL,fun τ hτ j hj => ?_⟩
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact hl τ hτ
  | succ n ih =>
    obtain ⟨L,hL,hl⟩ := ih
    obtain ⟨W',hW',hw',hs',h⟩ := profile_radial_iterate W hW hw hr hs (n+1)
    obtain ⟨M,_,hm⟩ := uniform_translation hC W' hW' hw' hr hs' k
    refine ⟨max L M,hL.trans (le_max_left _ _),fun τ hτ j hj => ?_⟩
    rcases Nat.eq_or_lt_of_le hj with he | he
    · rw [he,h τ]
      exact (hm τ hτ).mono (le_max_right _ _)
    · exact (hl τ hτ j (Nat.le_of_lt_succ he)).mono (le_max_left _ _)

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem uniform_radial_coeff {C : ℝ} (hC : 1 ≤ C)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    (k n : ℕ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ : ↥(normOne K) →ₜ* Circle,
      (∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ C * ‖u.val.val - 1‖) →
      ∀ i : AngMode K, ContDiff ℝ ∞ (radialCoeff μ τ W hW i) ∧
      ∀ j ≤ n, ∀ x : ℝ, 0 < x →
        ‖radial^[j] (radialCoeff μ τ W hW i) x‖ ≤ L / (1 + (angHeight i : ℝ))^k := by
  obtain ⟨L,hL,hl⟩ := uniform_radial_profile hC W hW hw hr hs k n
  refine ⟨4^k * L,by positivity,?_⟩
  intro τ hτ i
  have hf := profile_smooth τ W hW hw hr (fun z hz => (hs z hz).1)
  rw [radialCoeff_eq]
  refine ⟨CompactFourier.coeff_smooth μ _ hf i,?_⟩
  intro j hj x hx
  rw [CompactFourier.coeff_radial μ _ hf i j]
  have he := hl τ hτ j hj x hx
  exact angular_decay μ _ k he.1 he.2 i

end SarnakK.Hecke
