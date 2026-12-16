module

public import SarnakK.CharBridgeElement
public import SarnakK.CharBridgeSignal
public import SarnakK.RadialSupport

/-! # Angular inversion on every fibre of associates -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace SarnakK.Hecke
open NumberField MeasureTheory SarnakK.ColourMatrix SarnakK.Frequency
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {b : ℕ}
local notation "V" => mixedEmbedding.mixedSpace K

private theorem weighted_unit_sum (σ : ↥(normOne K) →ₜ* Circle)
     {η : MulChar (labelRing K b) ℂ}
    {τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1)
    (F : C(↥(normOne K), ℂ)) (hF : HasCompactSupport F) (x : ↥(normOne K)) :
    HasSum (fun e : (𝓞 K)ˣ => η (reduceLabel K b e.val) * (σ (normUnits K e) : ℂ) * F (x * normUnits K e))
      ((τ x : ℂ) * twistedPeriod τ F hF (QuotientGroup.mk x)) := by
  have hs := periodize_hasSum (CompactFourier.wave τ⁻¹ * F)
    (hF.mul_left (f := fun y => CompactFourier.wave τ⁻¹ y)) x
  refine (hs.mul_left (τ x : ℂ)).congr_fun fun e => ?_
  symm
  have hu : (τ (normUnits K e) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have he : η (reduceLabel K b e.val) * (σ (normUnits K e) : ℂ) =
      (τ (normUnits K e) : ℂ)⁻¹ := by
    apply mul_right_cancel₀ hu
    rw [inv_mul_cancel₀ hu, mul_assoc]
    exact hτ e
  change (τ x : ℂ) * ((((τ (x * normUnits K e))⁻¹ : Circle) : ℂ) * F (x * normUnits K e)) = _
  rw [he,map_mul τ,Circle.coe_inv,Circle.coe_mul,mul_inv_rev]
  have hx : (τ x : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [← mul_assoc,mul_left_comm (τ x : ℂ),mul_inv_cancel₀ hx,mul_one]

variable [MeasurableSpace (AngQuot K)] [BorelSpace (AngQuot K)]
    (μ : Measure (AngQuot K)) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

set_option maxHeartbeats 1000000 in
theorem EigenResidue.element_expansion {η : MulChar (labelRing K b) ℂ}
    {C : 𝓞 K → ℂ} (hC : EigenResidue η C)
    {σ τ : ↥(normOne K) →ₜ* Circle}
    (hτ : ∀ e : (𝓞 K)ˣ, η (reduceLabel K b e.val) * ((σ * τ) (normUnits K e) : ℂ) = 1)
    (t : ℝ) (W : C(V, ℂ)) (hW : HasCompactSupport W) {Q : ℝ} (hQ : 0 < Q)
    (h : ∀ r : ℝ, 0 < r → Summable (fun ν => radialCoeff μ τ W hW ν r))
    (J : Ideal (𝓞 K)) :
    HasSum (fun ν => idealSignal (fun x => C x * angularFamily (σ * τ) ν (arch K x))
      (twistNorm t (radialCoeff μ τ W hW ν)) (Q ^ Module.finrank ℚ K) J)
      (elementSum (elementWeight C σ t W Q) J) := by
  by_cases hp : J.IsPrincipal ∧ J ≠ ⊥
  swap
  · rw [elementSum_zero (by simp [elementWeight]) hp]
    simp [idealSignal,onIdeal,hp]
  let y := genIdeal J
  have hy : y ≠ 0 := genIdeal_ne hp.1 hp.2
  have hj : J = Ideal.span {y} := genIdeal_eq hp.1
  have hu : elementSum (elementWeight C σ t W Q) J =
      ∑' e : (𝓞 K)ˣ, elementWeight C σ t W Q (y * (e : 𝓞 K)) :=
    (congrArg (elementSum _) hj).trans (elementSum_units _ hy)
  let r := (Ideal.absNorm J : ℝ) / Q ^ Module.finrank ℚ K
  have hn : 0 < (Ideal.absNorm J : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hp.2))
  have hr : 0 < r := div_pos hn (pow_pos hQ _)
  have hs := h r hr
  simp only [radialCoeff,dite_eq_left hr] at hs
  let x := direction (arch K y)
  have hi := CompactFourier.inversion μ (ang_separate K)
    (twistedPeriod τ (radialSlice W r) (radialSlice_compact W hW hr)) hs (QuotientGroup.mk x)
  let a := idealSign J * C y * (σ x : ℂ) * normOsc t r
  have he (e : (𝓞 K)ˣ) :
      elementWeight C σ t W Q (y * (e : 𝓞 K)) =
        a * (η (reduceLabel K b e.val) * (σ (normUnits K e) : ℂ) *
          radialSlice W r (x * normUnits K e)) := by
    have hwt : (weight .liouville (y * e.val) : ℂ) = idealSign J := by
      rw [← idealSign_principal (mul_ne_zero hy e.ne_zero),
        Ideal.span_singleton_mul_right_unit e.isUnit,← hj]
    have hc : C (y * e.val) = η (reduceLabel K b e.val) * C y := by
      rw [mul_comm,hC.mul _ _ e.ne_zero hy (e.isUnit.map _)]
    have ht : radialSlice W r (x * normUnits K e) = W (Q⁻¹ • arch K (y * e.val)) := by
      unfold r x
      conv_lhs => rw [hj]
      exact element_radial W hQ hy e
    rw [elementWeight,hwt,hc,direction_mul_unit hy,map_mul σ,Circle.coe_mul,
      Ideal.span_singleton_mul_right_unit e.isUnit,← hj,ht]
    unfold a x r
    ring
  rw [hu]
  simp_rw [he]
  rw [tsum_mul_left,(weighted_unit_sum σ hτ _ (radialSlice_compact W hW hr) x).tsum_eq]
  refine ((hi.mul_left (τ x : ℂ)).mul_left a).congr_fun fun ν => ?_
  rw [idealSignal,onIdeal,ite_eq_left hp]
  change idealSign J * (C y * ((σ x : ℂ) * (τ x : ℂ) * (ν (QuotientGroup.mk x) : ℂ))) *
    (normOsc t r * radialCoeff μ τ W hW ν r) = _
  rw [radialCoeff,dite_eq_left hr]
  unfold a
  ring

end SarnakK.Hecke
