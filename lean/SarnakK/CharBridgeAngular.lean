module

public import SarnakK.CharBridgeShell
public import SarnakK.CharBridgePull
public import SarnakK.CharBridgeSignalBound

/-!
# Uniform low-frequency estimate for the Liouville weight

All constants precede the modulus, the residue orbit, the character
and the scale. There is no exclusion of the trivial residue character.
The remaining growth statement is on the same Hecke family as the
class twists used in the proof.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory Set SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K]
local notation "V" => mixedEmbedding.mixedSpace K
local notation "dK" => Module.finrank ℚ K

set_option maxHeartbeats 2200000 in
theorem signed_angular (H : Hypothesis K)
    (W : C(V, ℂ)) (hW : HasCompactSupport W) (hw : ContDiff ℝ ∞ W)
    {r R : ℝ} (hr : 0 < r) (hs : ∀ z, W z ≠ 0 → mixedEmbedding.norm z ∈ Icc r R)
    {C : ℝ} (hC : 0 ≤ C) :
    ∃ A Lτ : ℝ, 0 ≤ A ∧ 1 ≤ Lτ ∧
    ∀ {b : ℕ}, 0 < b → ∀ η : MulChar (labelRing K b) ℂ, ∀ F : 𝓞 K → ℂ, EigenResidue η F →
    ∀ σ : ↥(normOne K) →ₜ* Circle, ∃ τ : ↥(normOne K) →ₜ* Circle,
    ∃ χ : AngMode K → HeckeCharacter K,
    ∃ D : ∀ (i : AngMode K) (ψ : ClassChar K), Regularized ((idealClassMap K).twist (χ i) ψ),
    (∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1) ∧
    (∀ u : ↥(normOne K), ‖((τ⁻¹) u : ℂ) - 1‖ ≤ Lτ * ‖u.val.val - 1‖) ∧
    (∀ i ψ, MatchesRay b (angularFamily (σ * τ) i) ((idealClassMap K).twist (χ i) ψ)) ∧
    ∀ {B T : ℝ}, 1 ≤ B → 1 ≤ T →
    (∀ i ψ, DiskGrowth (D i ψ) B (T * (1 + (angHeight i : ℝ))) C) →
    ∀ t : ℝ, ∀ {Q : ℝ}, 0 < Q → ∀ {a : 𝓞 K}, a ≠ 0 →
      ‖∑' x, elementWeight F σ t W Q (a*x)‖ ≤
        A * (b : ℝ)^(3*dK) * (B*T)^inverseDegree C * (1 + |t|)^(inverseDegree C + 2) *
        (Q^dK / elemNorm a)^(15/16 : ℝ) := by
  let : MeasurableSpace (AngQuot K) := borel _
  let : BorelSpace (AngQuot K) := ⟨rfl⟩
  let μ : Measure (AngQuot K) := Measure.haarMeasure ⊤
  let : IsProbabilityMeasure μ :=
    ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (AngQuot K)))⟩
  let : μ.IsHaarMeasure := Measure.isHaarMeasure_haarMeasure _
  let N := inverseDegree C
  let d := Module.finrank ℝ V
  obtain ⟨U,_,hu⟩ := signed_signal_bound H
  obtain ⟨C₀,hC₀,hfin,hcard⟩ := angHeight_count μ
  obtain ⟨C₁,hC₁,hcomp⟩ := compact_compensator K
  obtain ⟨L,hL,hl⟩ := uniform_radial_coeff μ hC₁ W hW hw hr hs (N + (d+2)) (N+2)
  have hi := inverseCost_pos U
  have hm := squareMajorant_nonneg K
  have hr' := highRadialFactor_pos r R N
  refine ⟨C₀ * squareMajorant K * inverseCost U * highRadialFactor r R N * L,
    C₁,by positivity,hC₁,?_⟩
  intro b hb η F hF σ
  obtain ⟨τ,hτ,hphase⟩ := hcomp hb η σ
  choose χ hχ hRay using fun i : AngMode K =>
    hF.realize hb (angularLift_angular _) (angularFamily_compatible hτ i)
  choose D hD using fun i => hu (χ i)
  refine ⟨τ,χ,D,hτ,hphase,hχ,?_⟩
  intro B T hB hT hg t Q hQ a ha
  let q := Ideal.span {(b : 𝓞 K)}
  have hq : q ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr hb.ne')
  have hN : (Ideal.absNorm q : ℝ)^3 = (b : ℝ)^(3*dK) := by
    unfold q
    rw [Ideal.absNorm_span_natCast,NumberField.RingOfIntegers.rank,Nat.cast_pow,
      mul_comm 3 dK,pow_mul]
  have hQ' := div_pos (pow_pos hQ dK) (elemNorm_pos ha)
  have hrad := hl τ hphase
  have hsum := pointwise_radial_sum hC₀ hL hfin hcard (fun i => (hrad i).2)
  have hz := hF.pull_expansion μ hτ t W hW hQ hs hsum hRay ha
  let E := (Ideal.absNorm q : ℝ)^3 * squareMajorant K * inverseCost U
  have hE : 0 ≤ E := by unfold E; positivity
  have hb' : 0 < B := zero_lt_one.trans_le hB
  have ht' : 0 < T := zero_lt_one.trans_le hT
  refine (sum_signed_modes (t := t) hC₀ hL hfin hcard hr (fun i => (hrad i).1)
    (radialCoeff_support μ τ W hW hs) (fun i => (hrad i).2) hE hb' ht' hQ' hz ?_).trans_eq ?_
  · intro i
    have ht : 1 ≤ T * (1 + (angHeight i : ℝ)) :=
      one_le_mul_of_one_le_of_one_le hT (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact hD i hB ht hC (hg i) q hq _ ((hRay i).pull ha) hQ' hr _
      (twistNorm_smooth hr (hrad i).1 (radialCoeff_support μ τ W hW hs i) t)
      (twistNorm_support (radialCoeff_support μ τ W hW hs i) t)
  · unfold E
    rw [hN]
    unfold N
    ring

end SarnakK.Hecke
