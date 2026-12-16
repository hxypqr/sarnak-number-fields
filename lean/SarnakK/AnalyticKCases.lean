module

public import SarnakK.AnalyticKShift

/-! # The trivial and the non-norm theta identities suffice -/

@[expose] public section
noncomputable section
namespace SarnakK.Hecke
open NumberField Complex
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

/-- The theta identity for the trivial character is self-dual and has
no finite modulus. -/
def DedekindTheta (K : Type) [Field K] [NumberField K] : Prop :=
  ∃ c : ℂ, ∀ x : ℝ, 1 ≤ x →
    idealTheta (1 : HeckeCharacter K) ⟨0,0⟩ (NumberField.discr K).natAbs 0 c (1/x) =
    x * idealTheta (1 : HeckeCharacter K) ⟨0,0⟩ (NumberField.discr K).natAbs 0 c x

/-- The non-norm identity has neither a constant term nor an imaginary shift. -/
def NonNormTheta (K : Type) [Field K] [NumberField K] : Prop :=
  ∀ χ : HeckeCharacter K, (∀ t : ℝ, ¬IdelicPower χ t) →
    ∃ (P : InfinityType K) (f : Ideal (𝓞 K)) (ε : ℂ),
      P.Parameters χ ∧ ConductorIdeal χ f ∧ ‖ε‖ = 1 ∧
      ∀ x : ℝ, 0 < x → idealHeat χ P (conductorScale f) (-Real.log x) =
        (ε * x) * idealHeat χ⁻¹ P.dual (conductorScale f) (Real.log x)

theorem conductorScale_one :
    conductorScale (1 : Ideal (𝓞 K)) = ((NumberField.discr K).natAbs:ℝ) := by
  simp [conductorScale]

theorem DedekindTheta.all_positive (h : DedekindTheta K) :
    ∃ c : ℂ, ∀ x : ℝ, 0 < x →
      idealTheta (1 : HeckeCharacter K) ⟨0,0⟩ (conductorScale (1 : Ideal (𝓞 K))) 0 c (1/x) =
      x * idealTheta (1 : HeckeCharacter K) ⟨0,0⟩ (conductorScale (1 : Ideal (𝓞 K))) 0 c x := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun x hx => ?_⟩
  rw [conductorScale_one]
  rcases le_total 1 x with he | he
  · exact hc x he
  have h₀ := hc (1/x) ((one_le_div hx).mpr he)
  rw [one_div_one_div, ofReal_div,ofReal_one] at h₀
  have hm : (x:ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
  exact (by rw [h₀,one_div (x:ℂ),← mul_assoc,mul_inv_cancel₀ hm,one_mul])

theorem DedekindTheta.twist (h : DedekindTheta K) {χ : HeckeCharacter K} {t : ℝ}
    (ht : IdelicPower χ t) :
    ∃ c d ε : ℂ, ‖ε‖ = 1 ∧
      ThetaTransform χ (normType K t) (conductorScale (1 : Ideal (𝓞 K))) (some t) c d ε := by
  obtain ⟨c,hc⟩ := h.all_positive
  let q := conductorScale (1 : Ideal (𝓞 K))
  refine ⟨twistScalar q t * c,twistScalar q (-t) * c,(twistScalar q t)^2,
    by rw [norm_pow,twistScalar_norm,one_pow],fun x hx => ?_⟩
  have hn : twistScalar q t ≠ 0 := norm_ne_zero_iff.mp (by rw [twistScalar_norm]; exact one_ne_zero)
  have hs : -twistShift (some t) = ((-t:ℝ):ℂ) * I := by simp [twistShift]
  rw [hs,normType_dual,ht.inverse.shifted_theta,
    show twistShift (some t) = (t:ℂ)*I from rfl,ht.shifted_theta,hc x hx,twistScalar_neg]
  change twistScalar q t * (x * _) = (_ * _) * ((twistScalar q t)⁻¹ * _)
  field_simp

theorem ThetaInversion.of_cases (hz : DedekindTheta K) (hn : NonNormTheta K) :
    ThetaInversion K := by
  intro χ
  by_cases hu : χ = 1
  · subst χ
    have h := trivial_idelic K
    obtain ⟨c,d,ε,hε,he⟩ := hz.twist h
    refine ⟨normType K 0,1,some 0,c,d,ε,h.parameters,h.conductor_one,hε,?_,
      (fun h => nomatch h),fun _ => ⟨rfl,normType_zero⟩,he⟩
    rintro _ h'
    exact Option.some.inj h' ▸ h
  by_cases ht : ∃ t, IdelicPower χ t
  · obtain ⟨t,h⟩ := ht
    obtain ⟨c,d,ε,hε,he⟩ := hz.twist h
    refine ⟨normType K t,1,some t,c,d,ε,h.parameters,h.conductor_one,hε,?_,
      (fun h => nomatch h),fun h => (hu h).elim,he⟩
    intro r hr
    exact Option.some.inj hr ▸ h
  obtain ⟨P,f,ε,hP,hf,hε,he⟩ := hn χ (not_exists.mp ht)
  refine ⟨P,f,none,0,0,ε,hP,hf,hε,(fun _ h => nomatch h),fun _ => ⟨rfl,rfl⟩,
    fun h => (hu h).elim,fun x hx => ?_⟩
  simpa [idealTheta,twistShift,mellinTilt,Real.log_inv] using he x hx

end SarnakK.Hecke
