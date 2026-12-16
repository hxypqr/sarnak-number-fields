module

public import SarnakK.CharBridgeSignal
public import SarnakK.CharBridgeRay

/-!
# A single angular mode on arbitrary residue orbits

The entire part above the modulus is summed geometrically. The cubic
factor in its norm is adequate even when the chosen label is not a unit.
-/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Set SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical ContDiff

variable {K : Type} [Field K] [NumberField K] {q : Ideal (𝓞 K)} {χ : HeckeCharacter K}

theorem EigenRay.transfer {F : 𝓞 K → ℂ} (h : EigenRay q χ F) (hq : q ≠ ⊥)
    {f : ℝ → ℂ} {R X A : ℝ} (hX : 0 < X) (hs : ∀ x, f x ≠ 0 → x ≤ R)
    (hc : ∀ Y : ℝ, 0 < Y → ∀ c : ClassGroup (𝓞 K), Summable (signedClass q c χ f Y) ∧
      ‖∑' J, signedClass q c χ f Y J‖ ≤ A * Y ^ (15/16 : ℝ)) (hA : 0 ≤ A) :
    ‖∑' J, idealSignal F f X J‖ ≤ (Ideal.absNorm q : ℝ)^2 * (A * X^(15/16 : ℝ)) := by
  have he := (idealSignal_summable F hX hs).hasSum.tsum_fiberwise (smoothPart q)
  have hb (B : SmoothPart q) :
      ‖∑' J : (smoothPart q) ⁻¹' {B}, idealSignal F f X J.val‖ ≤
        B.cost * (A * X ^ (15/16 : ℝ)) := by
    obtain ⟨ha,ht⟩ := hc _ (div_pos hX B.norm_pos) (classOfIdeal B.val)⁻¹
    refine ((h.signal_part B f X ha).trans ht).trans_eq ?_
    rw [SmoothPart.cost,Real.div_rpow hX.le B.norm_pos.le,Real.rpow_neg B.norm_pos.le]
    ring
  rw [← he.tsum_eq]
  refine (norm_tsum_le_tsum_norm he.summable.norm).trans ?_
  obtain ⟨hm,hm'⟩ := smoothPart_sum hq
  refine (he.summable.norm.tsum_le_tsum hb (hm.mul_right _)).trans ?_
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right hm' (by positivity)

theorem signed_signal_bound (H : Hypothesis K) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ χ : HeckeCharacter K,
      ∃ D : ∀ ψ : ClassChar K, Regularized ((idealClassMap K).twist χ ψ),
      ∀ {B T C : ℝ}, 1 ≤ B → 1 ≤ T → 0 ≤ C →
      (∀ ψ, DiskGrowth (D ψ) B T C) →
      ∀ q : Ideal (𝓞 K), q ≠ ⊥ →
      ∀ F : 𝓞 K → ℂ, EigenRay q χ F → ∀ {X r R : ℝ}, 0 < X → 0 < r →
      ∀ f : ℝ → ℂ, ContDiff ℝ ∞ f → (∀ x, f x ≠ 0 → x ∈ Icc r R) →
        ‖∑' J, idealSignal F f X J‖ ≤
          (Ideal.absNorm q : ℝ)^3 * squareMajorant K * inverseCost U *
          (B * T)^inverseDegree C * highMellinCost (inverseDegree C) f *
          X ^ (15/16 : ℝ) / 2 := by
  obtain ⟨U,hU,hu⟩ := (idealClassMap K).signed_class_bound H
  refine ⟨U,hU,?_⟩
  intro χ
  obtain ⟨D,hD⟩ := hu χ
  refine ⟨D,?_⟩
  intro B T C hB hT hC hg q hq F hF X r R hX hr f hf hs
  let A := (Ideal.absNorm q : ℝ) * squareMajorant K * inverseCost U *
    (B*T)^inverseDegree C * highMellinCost (inverseDegree C) f / 2
  have hA : 0 ≤ A := by
    have hi := inverseCost_pos U
    have hm := squareMajorant_nonneg K
    have hw := highMellinCost_nonneg (inverseDegree C) f
    have hb : 0 < B := by linarith
    have ht : 0 < T := by linarith
    unfold A
    positivity
  refine (hF.transfer hq hX (fun x hx => (hs x hx).2) ?_ hA).trans_eq ?_
  · intro Y hY c
    obtain ⟨ha,hb⟩ := hD hB hT hC hg q hq hY hr f hf hs c
    exact ⟨ha,hb.trans_eq (by unfold A; ring)⟩
  · unfold A
    ring

end SarnakK.Hecke
