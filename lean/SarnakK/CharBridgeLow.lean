module

public import SarnakK.CharBridgeAngular
public import SarnakK.CharBridgePhase
public import SarnakK.CharBridgeSavings

/-!
# Cancellation of the low archimedean frequencies

The remaining conductor input involves the pole-cleared functions
of the actual class twists. The compactness constant is uniform in
the modulus, the angular modulation and the residue eigenfunction.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField Set Filter SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

def LowGrowth (b : ℕ) (σ : ↥(normOne K) →ₜ* Circle) (L C M : ℝ) : Prop :=
  ∀ τ : ↥(normOne K) →ₜ* Circle,
    (∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ L * ‖u.val.val - 1‖) →
    ∀ χ : AngMode K → HeckeCharacter K,
    ∀ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    (∀ i ψ, MatchesRay b (angularFamily (σ * τ) i) ((idealClassMap K).twist (χ i) ψ)) →
    ∃ B T : ℝ, 1 ≤ B ∧ 1 ≤ T ∧ B*T ≤ M ∧
      ∀ i ψ, DiskGrowth (D i ψ) B (T * (1 + (angHeight i : ℝ))) C

theorem low_frequencies (H : Hypothesis K)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ m : ℕ, ∀ᶠ X : ℝ in atTop,
      ∀ {b : ℕ}, 0 < b → (b : ℝ) ≤ (Real.log X)^m →
      ∀ η : MulChar (labelRing K b) ℂ, ∀ F : 𝓞 K → ℂ, EigenResidue η F →
      ∀ σ : ↥(normOne K) →ₜ* Circle, LowGrowth b σ L C ((Real.log X)^m) →
      ∀ t : ℝ, 1 + |t| ≤ (Real.log X)^m →
      ∀ Y : ℝ, 0 < Y → X ≤ Y^2 →
        ‖∑' x, phaseWeight F σ t W Y x‖ / Y^dK ≤ Y^(-(dK:ℝ)/32) := by
  obtain ⟨A,L,hA,hL,ha⟩ := signed_angular H W hW hw hr hs hC
  refine ⟨L,hL,?_⟩
  intro m
  filter_upwards [low_cost m (inverseDegree C) dK Module.finrank_pos A hA] with X hx
  intro b hb hb' η F hF σ hσ t ht Y hY hXY
  obtain ⟨τ,χ,D,_,hτ,hray,hg⟩ := ha hb η F hF σ
  obtain ⟨B,T,hB,hT,hBT,h⟩ := hσ τ hτ χ D hray
  have hp : 0 ≤ B*T := zero_le_one.trans (one_le_mul_of_one_le_of_one_le hB hT)
  rw [phaseWeight_norm_sum F σ t W hY]
  have him := hg hB hT h t hY (one_ne_zero : (1 : 𝓞 K) ≠ 0)
  simp only [one_mul,elemNorm_one,div_one] at him
  exact low_normalize hY (him.trans
    (hx Y b (B*T) t hY hXY (Nat.cast_nonneg _) hp hb' hBT ht))

end SarnakK.Hecke
